import Yuta.Ownership_Memory_Reserve
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (rank)

def inputsModes : List YutaUsage.Grant → List Bool → List YutaUsage.Grant
  | m::ms,false::bits => m :: inputsModes ms bits
  | m::ms,true::bits => keep m :: m :: inputsModes ms bits
  | _,_ => []

def recCost : List YutaUsage.Grant → List Bool → Nat
  | _::ms,false::bits => recCost ms bits
  | m::ms,true::bits => rank (m.weight.get 1) + recCost ms bits
  | _,_ => 0

def fieldModes (k : String) (fs : List Field) := (fs.map (Field.binding k)).map Binder.mode

theorem growRoute {k motive b fs bits out} (z : Yuta.Term.grow k motive b fs bits = .ok out) :
    out.ctx.reverse.map Binder.mode = b.ctx.reverse.map Binder.mode ++ inputsModes (fieldModes k fs) bits ∧
    descentCost out.recursive 1 = descentCost b.recursive 1 + recCost (fieldModes k fs) bits := by
  induction fs generalizing b bits with
  | nil =>
    cases bits with
    | nil => rw [Yuta.Term.grow] at z; cases z; simp [fieldModes,inputsModes,recCost]
    | cons => contradiction
  | cons a fs ih =>
    cases bits with
    | nil => contradiction
    | cons bit bits =>
      cases bit with
      | false =>
        rw [Yuta.Term.grow] at z
        simpa [fieldModes,Branch.push,Branch.arg,inputsModes,recCost] using ih z
      | true =>
        cases a with
        | stored => contradiction
        | child m ix =>
          rw [Yuta.Term.grow] at z
          obtain ⟨q,w⟩ := ih z
          constructor
          · simpa [Branch.push,Binder.descend,Branch.arg,Field.binding,fieldModes,inputsModes] using q
          · simp [Branch.push,descentCost] at w
            simp [fieldModes,Field.binding,recCost,descentCost] at *
            omega

inductive Pis : Expr → List YutaUsage.Grant → Prop where
  | nil : Pis t []
  | cons : Pis t ms → Pis (.pi k m A t) (m::ms)

theorem Pis.run {t ms} (h : Pis t ms) (σ : Sub) : Pis (Yuta.Metatheory.run σ t) ms := by
  induction h generalizing σ with
  | nil => exact .nil
  | cons _ ih => rw [runPi]; exact .cons (ih _)

theorem Pis.given {t ms} (h : Pis t ms) (seen Ps ps : List Expr) (sz : Ps.length = ps.length) :
    Pis (Yuta.Typing.given .once seen Ps ps t) (List.replicate Ps.length .index ++ ms) := by
  induction Ps generalizing ps seen with
  | nil => simpa [Yuta.Typing.given] using h
  | cons P Ps ih =>
    cases ps with
    | nil => simp at sz
    | cons p ps =>
      rw [Yuta.Typing.given,List.length_cons,List.replicate_succ,List.cons_append]
      apply Pis.cons
      rw [← runShift]
      exact (ih _ _ (by simpa using sz)).run _

theorem pisFold (bs : Ctx) (t : Expr) {ms} (z : Pis t ms) :
    Pis (bs.foldl (fun t b => Expr.pi .once b.mode b.ty t) t) (bs.reverse.map Binder.mode ++ ms) := by
  induction bs generalizing t ms with
  | nil => exact z
  | cons b bs ih =>
    simp only [List.foldl_cons,List.reverse_cons,List.map_append,List.append_assoc,List.singleton_append,
      List.map_cons,List.map_nil]
    exact ih _ (.cons z)

theorem cutRoute (k : String) (fs : List Field) (n : Nat) (bits : List Bool)
    (params : fieldModes k (fs.take n) = List.replicate n .index)
    (skip : bits.take n = List.replicate n false) :
    inputsModes (fieldModes k fs) bits =
      List.replicate n .index ++ inputsModes (fieldModes k (fs.drop n)) (bits.drop n) ∧
    recCost (fieldModes k fs) bits = recCost (fieldModes k (fs.drop n)) (bits.drop n) := by
  induction n generalizing fs bits with
  | zero => simp
  | succ n ih =>
    cases fs with
    | nil => simp [fieldModes,List.replicate_succ] at params
    | cons a fs =>
      cases bits with
      | nil => simp [List.replicate_succ] at skip
      | cons h bits =>
        simp only [List.take_succ_cons,List.replicate_succ,List.cons.injEq] at skip
        simp only [List.take_succ_cons,fieldModes,List.map_cons,List.replicate_succ,List.cons.injEq] at params
        obtain ⟨x,y⟩ := ih fs bits params.2 skip.2
        rw [skip.1]
        simp [fieldModes,params.1,inputsModes,recCost,List.replicate_succ] at x y ⊢
        exact ⟨x,y⟩

theorem scopeRoute {k} {f : Yuta.Typing.Decl} {ps row bits motive b j}
    (un : uniform f.params f.shape = true) (mem : row ∈ f.shape.rows)
    (len : List.length ps = f.params) (scope : branchScope f.params k ps row bits motive = .ok b) :
    Pis (Yuta.Typing.given .once [] (f.shape.indices.take f.params) ps (b.expected k j row motive))
      (inputsModes (fieldModes k row.fields) bits) ∧
    recCost (fieldModes k row.fields) bits = descentCost b.recursive 1 := by
  obtain ⟨skip,_,grow⟩ := scopeOK scope
  have le := uniformLength un
  have size : (f.shape.indices.take f.params).length = f.params := by simp; omega
  have eq : fieldModes k (row.fields.take f.params) = List.replicate f.params .index := by
    rw [(uniformRow un mem).fields]
    conv => rhs; rw [← size]
    generalize f.shape.indices.take f.params = l
    induction l <;> simp [fieldModes,List.replicate_succ,Field.binding,Binder.index,List.map_map] at * <;> assumption
  obtain ⟨x,y⟩ := cutRoute k _ _ _ eq skip
  obtain ⟨ctx,cost⟩ := growRoute grow
  simp only [List.reverse_nil,List.map_nil,List.nil_append,show descentCost [] 1 = 0 by rfl,Nat.zero_add] at ctx cost
  rw [x,y,← ctx]
  refine ⟨?_,cost.symm⟩
  have z := (pisFold b.ctx (b.goal k j row motive) .nil)
  rw [List.append_nil] at z
  have r := z.given [] (f.shape.indices.take f.params) ps (size.trans len.symm)
  rw [size] at r
  exact r

end Yuta.Memory
