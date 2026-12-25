import Surface.Machine
import research.UK3.ComputeLaws

/-! What the machine shows is what the kernel computes. Both evaluate in the
same order, so each machine value is matched with the kernel's value: what the
machine leaves out matches anything, and so does anything with a value the
kernel is stuck on, which no result can show. -/
namespace Surface.Machine
open UK2 UK2.Expr UK25

private theorem bindOK {α β : Type} {u : E α} {f : α → E β} {b : β} :
    (u >>= f) = .ok b ↔ ∃ a, u = .ok a ∧ f a = .ok b := by
  cases u <;> simp [Bind.bind,Except.bind]
private theorem pureOK {α : Type} {a b : α} : (pure a : E α) = .ok b ↔ a = b :=
  Except.ok.injEq a b |>.to_iff
private theorem noThrow {α : Type} {m : String} {b : α} : ¬ (throw m : E α) = .ok b := nofun

def Stuck : Val → Prop
  | .free _ | .level _ | .global _ | .app .. | .split .. | .elim .. => True
  | _ => False

mutual
inductive Same (d : Env) : Value → Val → Prop where
  | absent : Same d .absent v
  | stuck : Stuck v → Same d x v
  | node {f row} : family d k = .ok f → f.rows[j]? = some row → row.fields.length = xs.length →
      Sames d xs ys → Same d (.node k j xs) (.node k j ys)
  | pair : Part d b.live x x' → Part d c.live y y' →
      Same d (.pair x y) (.pair (.sigma h b c s t) x' y')
  | fn : genAt d n live t = .ok body → Sames d g h → Same d (.fn g body) (.fn h k b a t)
/-- What a pair keeps exists exactly when its binder is live. -/
inductive Part (d : Env) : Bool → Value → Val → Prop where
  | dead : Part d false .absent v
  | live : x.isAbsent = false → Same d x v → Part d true x v
inductive Sames (d : Env) : List Value → List Val → Prop where
  | nil : Sames d [] []
  | cons : Same d x y → Sames d xs ys → Sames d (x::xs) (y::ys)
end

variable {d : Env}

theorem Part.same {b x v} (h : Part d b x v) : Same d x v := by
  cases h with
  | dead => exact .absent
  | live _ h => exact h

theorem Sames.size {xs ys} (h : Sames d xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ t => simp [ih t]

theorem Sames.get {xs ys} (h : Sames d xs ys) {i : Nat} {x} (e : xs[i]? = some x) (z : Val) :
    Same d x ((ys[i]?).getD z) := by
  induction xs generalizing ys i with
  | nil => simp at e
  | cons a xs ih =>
    cases h with
    | cons p q =>
      cases i with
      | zero => simp at e; subst x; simpa using p
      | succ i => simpa using ih q (by simpa using e)

theorem mapGet {α β : Type} {f : α → E β} {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) {i : Nat} {y} (e : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  induction xs generalizing ys i with
  | nil => cases h; simp at e
  | cons a xs ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,p,bs,q,rfl⟩ := h
    cases i with
    | zero => simp at e; subst y; exact ⟨a,by simp,p⟩
    | succ i => simpa using ih q (by simpa using e)

/-! ### Entering an arm -/

/-- How many binders an arm has for these fields. -/
def width : List Bool → Nat
  | [] => 0
  | r::rs => (if r then 2 else 1) + width rs

theorem slotsWidth (k : String) (zs : List (Field × Bool)) :
    (slots k zs).length = width (zs.map Prod.snd) := by
  suffices H : ∀ g : List Bool, (zs.foldl (fun g (f,r) =>
      let l := (f.binding k).mode.live
      if r then l::(keep (f.binding k).mode).live::g else l::g) g).length = g.length + width (zs.map Prod.snd) by
    simpa [slots] using H []
  induction zs with
  | nil => simp [width]
  | cons z zs ih =>
    intro g
    obtain ⟨f,r⟩ := z
    simp only [List.foldl_cons,ih,List.map_cons,width]
    cases r <;> simp <;> omega

theorem stripSucc {n t body} (h : strip (n+1) t = .ok body) :
    ∃ k b a u, t = .lam k b a u ∧ strip n u = .ok body := by
  cases t <;> simp only [strip] at h <;> try (exact absurd h noThrow)
  exact ⟨_,_,_,_,rfl,h⟩

theorem evalLam {m g k b a t v} (h : Val.eval m g (.lam k b a t) = .ok v) : v = .fn g k b a t := by
  cases m with
  | zero => exact absurd h noThrow
  | succ m => simp only [Val.eval,Val.evalLayer,pureOK] at h; exact h.symm

theorem enterSame {m n key p mot bs codes body}
    {g : List Value} {env : List Val}
    (ih : ∀ x x' a v, Same d x x' → dispatchAt n g p codes x = .ok a →
      Val.dispatch m env key p mot bs x' = .ok v → Same d a v) :
    ∀ (rs : List Bool) (xs : List Value) (xs' : List Val) (t : Expr) (q : Nat) (h : List Value) (env' : List Val) f frame v,
      rs.length = xs.length → Sames d xs xs' → Sames d h env' →
      strip (width rs) t = .ok body → Val.eval q env' t = .ok f →
      enter (dispatchAt n g p codes) (xs.zip rs) h = .ok frame →
      Val.feed (Val.call (Val.eval m)) (Val.dispatch m env key p mot bs) f (xs'.zip rs) = .ok v →
      ∃ q env'', Sames d frame env'' ∧ Val.eval q env'' body = .ok v := by
  intro rs
  induction rs with
  | nil =>
    intro xs xs' t q h env' f frame v len sx sh st ev en fe
    cases xs with
    | cons => simp at len
    | nil =>
      cases sx
      simp only [List.zip_nil_right,enter,Val.feed,pureOK,Except.ok.injEq] at en fe
      simp only [width,strip,Except.ok.injEq] at st
      subst frame; subst v; subst t
      exact ⟨q,env',sh,ev⟩
  | cons r rs rec =>
    intro xs xs' t q h env' f frame v len sx sh st ev en fe
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases sx with
      | @cons _ x' _ xs' s sx =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at len
      cases r with
      | false =>
        rw [show width (false::rs) = width rs + 1 by simp [width]; omega] at st
        obtain ⟨_,_,_,u,rfl,st⟩ := stripSucc st
        cases evalLam ev
        simp only [List.zip_cons_cons,enter] at en
        simp only [List.zip_cons_cons,Val.feed,Val.call,bindOK,Bool.false_eq_true,ite_false] at fe
        obtain ⟨f',e,fe⟩ := fe
        exact rec xs xs' u m _ _ f' frame v len sx (.cons s sh) st e en fe
      | true =>
        rw [show width (true::rs) = (width rs + 1) + 1 by simp [width]; omega] at st
        obtain ⟨_,_,_,u,rfl,st1⟩ := stripSucc st
        obtain ⟨_,_,_,w,rfl,st2⟩ := stripSucc st1
        cases evalLam ev
        simp only [List.zip_cons_cons,enter,bindOK] at en
        obtain ⟨a,ea,en⟩ := en
        simp only [List.zip_cons_cons,Val.feed,Val.call,bindOK,ite_true] at fe
        obtain ⟨f',e,y,ey,f2,e2,fe⟩ := fe
        cases evalLam e
        simp only at e2
        exact rec xs xs' w m _ _ f2 frame v len sx
          (.cons (ih x x' a y s ea ey) (.cons s sh)) st2 e2 en fe

/-! ### Evaluation -/

theorem keptOK {b code c} (h : kept b code = .ok c) :
    (b = false ∧ c = .absent) ∨ (b = true ∧ code = .ok c ∧ c.isAbsent = false) := by
  cases b with
  | false => simp only [kept,Bool.not_false,ite_true,pureOK] at h; exact .inl ⟨rfl,h.symm⟩
  | true =>
    simp only [kept,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at h
    obtain ⟨c',e,h⟩ := h
    split at h
    · simp only [bindOK] at h; obtain ⟨_,h,_⟩ := h; exact absurd h noThrow
    · rename_i no
      simp only [pureOK] at h
      subst c'
      exact .inr ⟨rfl,e,by simpa using no⟩

/-- The arms that `genAt` made for a case analysis. -/
def Arms (d : Env) (k : String) (p : List (List Bool)) (bs : List Expr) (codes : List Code) :=
  ∃ f n live, family d k = .ok f ∧ p.length = bs.length ∧ f.rows.length = bs.length ∧
    ((f.rows.zip p).zip bs).mapM (fun ((row,bits),b) => do
      let s := slots k (row.fields.zip bits)
      genAt d n (s ++ live) (← strip s.length b)) = .ok codes

theorem same (n : Nat) :
    (∀ l m live t c g env a v, genAt d l live t = .ok c → Sames d g env →
      evalAt n g c = .ok a → Val.eval m env t = .ok v → Same d a v) ∧
    (∀ m g env k p mot bs codes x x' a v, Sames d g env → Arms d k p bs codes → Same d x x' →
      dispatchAt n g p codes x = .ok a → Val.dispatch m env k p mot bs x' = .ok v → Same d a v) := by
  induction n with
  | zero => constructor <;> intros <;> rename_i h _ <;> exact absurd h noThrow
  | succ n ih =>
    obtain ⟨ev,di⟩ := ih
    have gone : ∀ {g a v}, evalAt (n+1) g .absent = .ok a → Same d a v := by
      intro g a v h
      simp only [evalAt,pureOK] at h
      subst a; exact .absent
    constructor
    · intro l m live t c g env a v ge sg em ek
      cases l with
      | zero => exact absurd ge noThrow
      | succ l =>
      cases m with
      | zero => exact absurd ek noThrow
      | succ m =>
      cases t with
      | var i =>
        simp only [genAt] at ge
        split at ge <;> simp only [pureOK] at ge <;> subst c
        · simp only [evalAt] at em
          split at em
          · exact absurd em noThrow
          · exact absurd em noThrow
          · rename_i x _ e
            simp only [pureOK] at em; subst a
            simp only [Val.eval,Val.evalLayer,pureOK] at ek; subst v
            exact sg.get e _
        · exact gone em
      | global => simp only [genAt] at ge; exact absurd ge noThrow
      | univ | pi | sigma | fam =>
        simp only [genAt,pureOK] at ge; subst c; exact gone em
      | lam k b x t =>
        simp only [genAt,bindOK,pureOK] at ge
        obtain ⟨body,ge,rfl⟩ := ge
        simp only [evalAt,pureOK] at em; subst a
        cases evalLam ek
        exact .fn ge sg
      | app f x =>
        simp only [genAt,bindOK,pureOK] at ge
        obtain ⟨cf,gf,cx,gx,rfl⟩ := ge
        simp only [evalAt,bindOK] at em
        obtain ⟨vf,ef,em⟩ := em
        simp only [Val.eval,Val.evalLayer,bindOK] at ek
        obtain ⟨kf,hf,kx,hx,ek⟩ := ek
        have sf := ev _ _ _ _ _ _ _ _ _ gf sg ef hf
        cases vf with
        | fn h body =>
          simp only [bindOK] at em
          obtain ⟨vx,ex,em⟩ := em
          have sx := ev _ _ _ _ _ _ _ _ _ gx sg ex hx
          cases sf with
          | stuck s =>
            cases kf <;> simp only [Stuck] at s <;> simp only [Val.call,pureOK] at ek <;>
              (subst v; exact .stuck trivial)
          | fn gb sh => exact ev _ _ _ _ _ _ _ _ _ gb (.cons sx sh) em ek
        | _ => exact absurd em noThrow
      | intro k j xs =>
        simp only [genAt,bindOK] at ge
        obtain ⟨f,fam,ge⟩ := ge
        split at ge
        · rename_i row rowAt
          split at ge
          · rename_i len
            simp only [bindOK,pureOK] at ge
            obtain ⟨cs,gs,rfl⟩ := ge
            simp only [evalAt,bindOK,pureOK] at em
            obtain ⟨as,es,rfl⟩ := em
            simp only [Val.eval,Val.evalLayer,bindOK,pureOK] at ek
            obtain ⟨vs,ks,rfl⟩ := ek
            have len : row.fields.length = xs.length := by simpa using len
            suffices H : ∀ (fs : List Field) xs cs as vs, fs.length = xs.length →
                (fs.zip xs).mapM (fun (f,x) => if (f.binding k).mode.live then genAt d l live x else pure .absent) = .ok cs →
                cs.mapM (evalAt n g) = .ok as → Val.each (Val.eval m env) xs = .ok vs →
                Sames d as vs ∧ as.length = xs.length by
              obtain ⟨s,e⟩ := H _ _ _ _ _ len gs es ks
              exact .node fam rowAt (len.trans e.symm) s
            clear gs es ks len
            intro fs
            induction fs with
            | nil =>
              intro xs cs as vs len gs es ks
              cases xs with
              | cons => simp at len
              | nil => cases gs; cases es; cases ks; exact ⟨.nil,rfl⟩
            | cons f fs rec =>
              intro xs cs as vs len gs es ks
              cases xs with
              | nil => simp at len
              | cons x xs =>
                simp only [List.zip_cons_cons,List.mapM_cons,bindOK,pureOK] at gs
                obtain ⟨c,gc,cs,gs,rfl⟩ := gs
                simp only [List.mapM_cons,bindOK,pureOK] at es
                obtain ⟨a,ea,as,es,rfl⟩ := es
                simp only [Val.each,bindOK,pureOK] at ks
                obtain ⟨v,kv,vs,ks,rfl⟩ := ks
                obtain ⟨s,e⟩ := rec xs cs as vs (by simpa using len) gs es ks
                refine ⟨.cons ?_ s,by simp [e]⟩
                split at gc
                · exact ev _ _ _ _ _ _ _ _ _ gc sg ea kv
                · simp only [pureOK] at gc; subst c
                  cases n with
                  | zero => exact absurd ea noThrow
                  | succ n => simp only [evalAt,pureOK] at ea; subst a; exact .absent
          · simp only [bindOK] at ge; obtain ⟨_,ge,_⟩ := ge; exact absurd ge noThrow
        · exact absurd ge noThrow
      | pack s x y =>
        cases s with
        | sigma b c s t =>
          simp only [genAt,bindOK,pureOK] at ge
          obtain ⟨cx,gx,cy,gy,rfl⟩ := ge
          simp only [evalAt,bindOK,pureOK] at em
          obtain ⟨ax,⟨wx,ex,nx⟩,ay,⟨wy,ey,ny⟩,rfl⟩ := em
          simp only [Val.eval,Val.evalLayer,bindOK,pureOK] at ek
          obtain ⟨ks,hs,kx,hx,ky,hy,rfl⟩ := ek
          cases m with
          | zero => exact absurd hs noThrow
          | succ m =>
          simp only [Val.eval,Val.evalLayer,pureOK] at hs
          subst ks
          have part : ∀ {b code c w a t v}, kept b code = .ok c → code = genAt d l live t →
              evalAt n g c = .ok w → (if (w.isAbsent && !c.isAbsent) = true then
                (do let _ ← (throw "a part of a pair does not exist at run time" : E PUnit); pure w) else pure w) = .ok a →
              Val.eval (m+1) env t = .ok v → Part d b a v := by
            intro b code c w a t v hk hc he hn hv
            subst code
            rcases keptOK hk with ⟨rfl,rfl⟩ | ⟨rfl,gc,no⟩
            · cases n with
              | zero => exact absurd he noThrow
              | succ n =>
                simp only [evalAt,pureOK] at he; subst w
                simp only [Value.isAbsent,Code.isAbsent,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,pureOK] at hn
                subst a; exact .dead
            · split at hn
              · simp only [bindOK] at hn; obtain ⟨_,hn,_⟩ := hn; exact absurd hn noThrow
              · rename_i ok
                simp only [pureOK] at hn; subst w
                exact .live (by simpa [no] using ok) (ev _ _ _ _ _ _ _ _ _ gc sg he hv)
          exact .pair (part gx rfl ex (by simpa using nx) hx) (part gy rfl ey (by simpa using ny) hy)
        | _ => simp only [genAt] at ge; exact absurd ge noThrow
      | split x mot t =>
        simp only [genAt,bindOK,pureOK] at ge
        obtain ⟨cx,gx,ct,gt,rfl⟩ := ge
        simp only [evalAt,bindOK] at em
        obtain ⟨vx,ex,em⟩ := em
        simp only [Val.eval,Val.evalLayer,bindOK] at ek
        obtain ⟨kx,hx,ek⟩ := ek
        have sx := ev _ _ _ _ _ _ _ _ _ gx sg ex hx
        cases vx with
        | pair x y =>
          simp only at em
          cases sx with
          | stuck s =>
            cases kx <;> simp only [Stuck] at s <;> simp only [pureOK] at ek <;>
              (subst v; exact .stuck trivial)
          | pair p q => exact ev _ _ _ _ _ _ _ _ _ gt (.cons q.same (.cons p.same sg)) em ek
        | _ => exact absurd em noThrow
      | elim k p mot bs x =>
        simp only [genAt,bindOK] at ge
        obtain ⟨f,fam,ge⟩ := ge
        split at ge
        · rename_i len
          simp only [bindOK,pureOK] at ge
          obtain ⟨codes,gs,cx,gx,rfl⟩ := ge
          simp only [evalAt,bindOK] at em
          obtain ⟨vx,ex,em⟩ := em
          simp only [Val.eval,Val.evalLayer,bindOK] at ek
          obtain ⟨kx,hx,ek⟩ := ek
          simp only [Bool.and_eq_true,beq_iff_eq] at len
          exact di _ _ _ _ _ _ _ _ _ _ _ _ sg ⟨f,l,live,fam,len.1,len.2,gs⟩
            (ev _ _ _ _ _ _ _ _ _ gx sg ex hx) em ek
        · simp only [bindOK] at ge; obtain ⟨_,ge,_⟩ := ge; exact absurd ge noThrow
    · intro m g env k p mot bs codes x x' a v sg arms sx em ek
      cases m with
      | zero => exact absurd ek noThrow
      | succ m =>
      simp only [dispatchAt] at em
      cases x with
      | node k' j xs =>
        cases sx with
        | stuck s =>
          cases x' <;> simp only [Stuck] at s <;> simp only [Val.dispatch,Val.dispatchLayer,pureOK] at ek <;>
            (subst v; exact .stuck trivial)
        | @node _ _ _ ys f row fam rowAt len sxs =>
          simp only [Val.dispatch,Val.dispatchLayer] at ek
          split at ek
          · rename_i b bits e
            obtain ⟨rfl,ba,pa,size⟩ := UK3.Compute.armSome e
            simp only [bindOK] at ek
            obtain ⟨kf,hf,ek⟩ := ek
            simp only [pa] at em
            split at em
            · rename_i arm armAt
              simp only [bindOK] at em
              obtain ⟨frame,en,em⟩ := em
              obtain ⟨f',l,live,fam',lp,lr,gs⟩ := arms
              cases fam.symm.trans fam'
              obtain ⟨⟨⟨row',bits'⟩,b'⟩,at',ga⟩ := mapGet gs armAt
              obtain ⟨at1,at2⟩ := List.getElem?_zip_eq_some.mp at'
              obtain ⟨at1,at3⟩ := List.getElem?_zip_eq_some.mp at1
              cases ba.symm.trans at2
              cases pa.symm.trans at3
              cases rowAt.symm.trans at1
              simp only [bindOK] at ga
              obtain ⟨body,st,ga⟩ := ga
              have lx := sxs.size
              dsimp only at size len ba pa
              rw [slotsWidth,List.map_snd_zip (by omega)] at st
              obtain ⟨q,env',se,eb⟩ := enterSame (d := d) (n := n) (g := g) (env := env)
                (fun x x' a v s e e' => di m g env k p mot bs codes x x' a v sg ⟨f,l,live,fam,lp,lr,gs⟩ s e e')
                bits' xs ys b' m g env kf frame v (by omega) sxs sg st hf en ek
              exact ev _ _ _ _ _ _ _ _ _ ga se em eb
            · exact absurd em noThrow
          · simp only [pureOK] at ek; subst v; exact .stuck trivial
      | _ => exact absurd em noThrow

/-! ### Showing the result -/

theorem stuckHidden {v m l e u w} (s : Stuck v) (h : Val.readback m e v = .ok u) :
    payload d l u ≠ .ok w := by
  intro p
  cases l with
  | zero => exact absurd p noThrow
  | succ l =>
  cases m with
  | zero => exact absurd h noThrow
  | succ m =>
    cases v <;> simp only [Stuck] at s <;> simp only [Val.readback,Val.readLayer,bindOK,pureOK] at h
    all_goals first
      | (subst u; exact absurd p noThrow)
      | (obtain ⟨_,_,rfl⟩ := h; exact absurd p noThrow)
      | (obtain ⟨_,_,_,_,rfl⟩ := h; exact absurd p noThrow)
      | (obtain ⟨_,_,_,_,_,_,rfl⟩ := h; exact absurd p noThrow)
      | (obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h; exact absurd p noThrow)
      | skip

theorem fieldsShown {n m l e k}
    (ih : ∀ x v u a b, Same d x v → viewAt d n x = .ok a → Val.readback m e v = .ok u →
      payload d l u = .ok b → a = b) :
    ∀ (fs : List Field) xs ys us as bs, Sames d xs ys → ys.mapM (Val.readback m e) = .ok us →
      ((fs.zip xs).filter fun (f,_) => (f.binding k).mode.live).mapM (fun (_,x) => viewAt d n x) = .ok as →
      (retained ((fs.zip us).map fun (b,x) => ((b.binding k).mode,x))).mapM (payload d l) = .ok bs →
      as = bs := by
  intro fs
  induction fs with
  | nil => intro xs ys us as bs _ _ hv hp; simp only [List.zip_nil_left] at hv hp; cases hv; cases hp; rfl
  | cons f fs rec =>
    intro xs ys us as bs sx hr hv hp
    cases sx with
    | nil => cases hr; simp only [List.zip_nil_right] at hv hp; cases hv; cases hp; rfl
    | cons s sx =>
      simp only [List.mapM_cons,bindOK,pureOK] at hr
      obtain ⟨u,ru,us,hr,rfl⟩ := hr
      simp only [List.zip_cons_cons,List.filter_cons] at hv
      simp only [List.zip_cons_cons,List.map_cons,retained,List.flatMap_cons,visible] at hp
      cases live : (f.binding k).mode.live with
      | false =>
        simp only [live,Bool.false_eq_true,ite_false,List.nil_append] at hv hp
        exact rec _ _ _ _ _ sx hr hv hp
      | true =>
        simp only [live,ite_true,List.mapM_cons,List.singleton_append,bindOK,pureOK] at hv hp
        obtain ⟨a,va,as,hv,rfl⟩ := hv
        obtain ⟨b,pb,bs,hp,rfl⟩ := hp
        rw [ih _ _ _ _ _ s va ru pb,rec _ _ _ _ _ sx hr hv hp]

theorem partsShown {n m l e x x' y y' u w as bs} {b c : YutaUsage.Mode}
    (ih : ∀ x v u a b, Same d x v → viewAt d n x = .ok a → Val.readback m e v = .ok u →
      payload d l u = .ok b → a = b)
    (p : Part d b.live x x') (q : Part d c.live y y')
    (hx : Val.readback m e x' = .ok u) (hy : Val.readback m e y' = .ok w)
    (hv : ([x,y].filter fun v => !v.isAbsent).mapM (viewAt d n) = .ok as)
    (hp : (visible b u ++ visible c w).mapM (payload d l) = .ok bs) : as = bs := by
  unfold visible at hp
  have z : Value.absent.isAbsent = true := rfl
  generalize b.live = b at p hp
  generalize c.live = c at q hp
  cases p with
  | dead =>
    cases q with
    | dead => cases hv; cases hp; rfl
    | live no s =>
      simp only [List.filter_cons,List.filter_nil,z,no,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ite_true,ite_false,List.nil_append,List.mapM_cons,List.mapM_nil,bindOK,pureOK] at hv hp
      obtain ⟨_,a,_,rfl,rfl⟩ := hv; obtain ⟨_,b,_,rfl,rfl⟩ := hp
      rw [ih _ _ _ _ _ s a hy b]
  | live no s =>
    cases q with
    | dead =>
      simp only [List.filter_cons,List.filter_nil,z,no,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ite_true,ite_false,List.append_nil,List.mapM_cons,List.mapM_nil,bindOK,pureOK] at hv hp
      obtain ⟨_,a,_,rfl,rfl⟩ := hv; obtain ⟨_,b,_,rfl,rfl⟩ := hp
      rw [ih _ _ _ _ _ s a hx b]
    | live no' s' =>
      simp only [List.filter_cons,List.filter_nil,no,no',Bool.not_false,
        ite_true,List.singleton_append,List.mapM_cons,List.mapM_nil,bindOK,pureOK] at hv hp
      obtain ⟨_,a,_,⟨_,c,_,rfl,rfl⟩,rfl⟩ := hv; obtain ⟨_,b,_,⟨_,e,_,rfl,rfl⟩,rfl⟩ := hp
      rw [ih _ _ _ _ _ s a hx b,ih _ _ _ _ _ s' c hy e]

theorem shown (n : Nat) : ∀ m l e x v u a b, Same d x v → viewAt d n x = .ok a →
    Val.readback m e v = .ok u → payload d l u = .ok b → a = b := by
  induction n with
  | zero => intros; rename_i h _ _; exact absurd h noThrow
  | succ n ih =>
    intro m l e x v u a b s hv hr hp
    cases s with
    | absent => exact absurd hv noThrow
    | stuck s => exact absurd hp (stuckHidden s hr)
    | fn => exact absurd hv noThrow
    | @node k j xs ys f row fam rowAt len sx =>
      cases m with
      | zero => exact absurd hr noThrow
      | succ m =>
      cases l with
      | zero => exact absurd hp noThrow
      | succ l =>
      simp only [Val.readback,Val.readLayer,bindOK,pureOK] at hr
      obtain ⟨us,hr,rfl⟩ := hr
      simp only [viewAt,bindOK,fam,Except.ok.injEq,exists_eq_left',rowAt,pureOK] at hv
      obtain ⟨as,hv,rfl⟩ := hv
      simp only [payload,bindOK,fam,Except.ok.injEq,exists_eq_left',rowAt] at hp
      split at hp
      · simp only [bindOK,pureOK] at hp
        obtain ⟨bs,hp,rfl⟩ := hp
        rw [fieldsShown (fun x v u a b => ih m l e x v u a b) row.fields xs ys us as bs sx hr hv hp]
      · simp only [bindOK] at hp; obtain ⟨_,hp,_⟩ := hp; exact absurd hp noThrow
    | pair p q =>
      cases m with
      | zero => exact absurd hr noThrow
      | succ m =>
      cases l with
      | zero => exact absurd hp noThrow
      | succ l =>
      simp only [Val.readback,Val.readLayer,bindOK,pureOK] at hr
      obtain ⟨us,hs,ux,hx,uy,hy,rfl⟩ := hr
      cases m with
      | zero => exact absurd hs noThrow
      | succ m =>
      simp only [Val.readback,Val.readLayer,bindOK,pureOK] at hs
      obtain ⟨_,_,_,_,rfl⟩ := hs
      simp only [viewAt,bindOK,pureOK] at hv
      obtain ⟨as,hv,rfl⟩ := hv
      simp only [payload,bindOK,pureOK] at hp
      obtain ⟨bs,hp,rfl⟩ := hp
      rw [partsShown (fun x v u a b => ih (m+1) l e x v u a b) p q hx hy hv hp]

/-- When the machine and the kernel both show a result, it is the same one. -/
theorem agrees {n l t x u a b} (hx : load d t = .ok x) (ha : view d x = .ok a)
    (hu : computeAt n t = .ok u) (hb : payload d l u = .ok b) : a = b := by
  simp only [load,bindOK] at hx
  obtain ⟨c,gc,ec⟩ := hx
  simp only [computeAt,bindOK] at hu
  obtain ⟨v,ev,rv⟩ := hu
  exact shown _ _ _ _ _ _ _ _ _ ((same _).1 _ _ _ _ _ _ _ _ _ gc .nil ec ev) ha rv hb

#print axioms agrees
end Surface.Machine
