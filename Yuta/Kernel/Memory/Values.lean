import Yuta.Kernel.Memory.Capture
import Yuta.Kernel.Memory.Trace

/-! Closed settled terms have only introductions in runtime positions.
Derive a finite stack trace directly, including all their live fields. -/
namespace Yuta.Memory
open Model UK2 UK3 Param
open YutaUsage (Mode)
open UK3.Compute (settled)

def Pushes (ops : List Op) (n : Nat) :=
  ∀ (bs : Blocks) (a : History) (xs : List Yuta.Memory.Slot) (tail : List Op),
    ∃ a' ys, ys.length = n ∧ (∀ y ∈ ys, y.mode = linear) ∧
      Model.Trace bs ⟨a,xs,ops ++ tail⟩ ⟨a',ys ++ xs,tail⟩

def Emits (x : Emit) (n : Nat) := ∀ start, Pushes (x.run start).1 n

theorem Pushes.append {l r m n} (p : Pushes l m) (q : Pushes r n) :
    Pushes (l ++ r) (n+m) := by
  intro bs a xs tail
  obtain ⟨b,ys,f,g,j⟩ := p bs a xs (r ++ tail)
  obtain ⟨c,zs,h,i,k⟩ := q bs b (ys ++ xs) tail
  refine ⟨c,zs ++ ys,by simp [f,h],?_,?_⟩
  · intro y mem
    exact (List.mem_append.mp mem).elim (i y) (g y)
  · rw [List.append_assoc,List.append_assoc]
    exact j.trans k

theorem Pushes.build {l op k ms} (p : Pushes l (ms.filter Mode.live).length)
    (b : Build op k ms) : Pushes (l ++ [op]) 1 := by
  intro bs a xs tail
  obtain ⟨u,ys,len,m,r⟩ := p bs a xs (op::tail)
  refine ⟨u ++ [(k,paint (ms.filter Mode.live) ys)],[⟨linear,.ptr u.length⟩],rfl,by simp,?_⟩
  rw [List.append_assoc]
  exact r.trans (.cons (.new b len (fun x h => by rw [m x h]; rfl)) .nil)

theorem pushes_nil : Pushes [] 0 :=
  fun _ a _ _ => ⟨a,[],rfl,by simp,.nil⟩

theorem imm_emits : Emits (Frag.imm.code []) 1 :=
  fun _ _ a _ _ => ⟨a,[⟨linear,.unit⟩],rfl,by simp,.cons .unit .nil⟩

theorem fn_emits (m : Mode) (e : Frag) : Emits ((Frag.fn m e).code []) 1 := by
  intro start
  let idx := ((e.code (Frag.extend [m] [])).run start).2.length
  exact pushes_nil.build (.closure (m := m) (idx := idx) (ms := []))

theorem make_emits {op k ms es} (b : Build op k ms)
    (p : Emits (Frag.args es []) (ms.filter Mode.live).length) :
    Emits ((Frag.make op es).code []) 1 :=
  fun start => (p start).build b

theorem arg_emits {x : Frag} {xs n} (p : Emits (x.code []) 1)
    (q : Emits (Frag.args xs []) n) : Emits (Frag.args (x::xs) []) (n+1) := by
  intro start
  rw [Frag.args,Nat.add_comm]
  exact (q start).append (p ((Frag.args xs []).run start).2)

theorem fieldsTyped {s g seen bs xs} (h : Insts s g seen bs xs) :
    ∀ x ∈ xs, Has s g x := by
  induction h using Insts.rec (motive_1 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | nil => simp
  | cons j _ _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,j⟩
    · exact ih x m
  | _ => trivial

def Normal (s : Sig) (t : Expr) := Has s [] t ∧ settled t = true
theorem Normal.value {s t} (closed : s.holes = []) (h : Normal s t) :
    ∃ a, Param.Value s a t := by
  obtain ⟨⟨a,j⟩,z⟩ := h
  rcases valueOr j z rfl with v | ⟨k,_,m⟩
  · exact ⟨_,v⟩
  · simp [Sig.hole?,closed] at m

theorem Erase.emits {d : Column} (closed : d.sig.holes = []) {g t e}
    (er : Erase d g t e) : g = [] → Normal d.sig t → Emits (e.code []) 1 := by
  induction er using Erase.rec
    (motive_2 := fun g ms xs es _ => g = [] → (∀ x ∈ xs, Normal d.sig x) →
      Emits (Frag.args es []) (ms.filter Mode.live).length)
    (motive_3 := fun _ _ _ _ _ => True) with
  | var | app | split | elim =>
    intro _ h
    obtain ⟨_,v⟩ := h.value closed
    cases v
  | univ | pi | sigma | fam => exact fun _ _ => imm_emits
  | lam => exact fun _ _ => fn_emits _ _
  | pack _ _ ih =>
    rintro rfl ⟨⟨_,j⟩,z⟩
    obtain ⟨_,_,_,_,_,args,_⟩ := j.form
    simp only [settled,Bool.and_eq_true] at z
    apply make_emits .pack
    apply ih rfl
    intro x m
    refine ⟨fieldsTyped args _ m,?_⟩
    simp at m
    rcases m with rfl|rfl
    · exact z.1.2
    · exact z.2
  | intro _ _ _ ih =>
    rintro rfl ⟨⟨_,j⟩,z⟩
    obtain ⟨_,_,_,_,args,_⟩ := j.form
    simp only [settled,List.all_eq_true,List.forall_mem_map,id_eq] at z
    exact make_emits .intro (ih rfl (fun x m => ⟨fieldsTyped args _ m,z x m⟩))
  | nil => exact fun _ => pushes_nil
  | skip off _ ih =>
    rename_i eq norm
    simp only [List.filter_cons,off,Bool.false_eq_true,↓reduceIte]
    exact ih eq (fun x m => norm x (.tail _ m))
  | keep live _ _ x xs =>
    rename_i eq norm
    simp only [List.filter_cons,live,↓reduceIte,List.length_cons]
    exact arg_emits (x eq (norm _ (.head _))) (xs eq (fun y m => norm y (.tail _ m)))
  | empty | cons => trivial

theorem settles {s : Sig} {t p} (closed : s.holes = []) (h : Normal s t)
    (gen : Compiles s t p) : ∃ a v, Finishes p a v := by
  obtain ⟨e,er,rfl⟩ := gen
  obtain ⟨a,ys,len,m,tr⟩ := er.emits closed rfl h [] e.program.blocks [] [] []
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨mode,v⟩ := y
  have eq : mode = linear := m _ (.head _)
  subst mode
  rw [List.append_nil] at tr
  exact ⟨a,v,tr⟩

end Yuta.Memory
