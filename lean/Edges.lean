module
public import Local
public import Descend
public import Mathlib.Logic.Equiv.Sum

/-! A single exchange can be made at either factor. The two copies of
the middle position are paired separately; splicing exposes the outside
positions. The degree is support mass plus binomial loss. -/
@[expose] public section
noncomputable section
namespace SupportedSwap
open scoped Classical
namespace Pair
variable {X Y : Type} {s : X → Bool} {t : Y → Bool}

def carry (p : Pair t) (e : X ≃ Y) (hs : ∀ x, s x = t (e x)) : Pair s where
  act x := e.symm (p.act (e x))
  square x := by rw [e.apply_symm_apply,p.square,e.symm_apply_apply]
  flip x := by rw [hs,hs,e.apply_symm_apply,p.flip]

def keep [Fintype X] (p : Pair s) (h : X → Prop)
    (q : Pair (fun x : {x // ¬h x} => s x.val)) :
    Pair (fun x : {x // h x} => s x.val) :=
  let e := Equiv.sumCompl h
  let w : Pair (Sum.elim (fun x : {x // h x} => s x.val)
    (fun x : {x // ¬h x} => s x.val)) := p.carry e (by rintro (x | y) <;> rfl)
  w.trim q
end Pair

namespace Mark
open Equiv Finset
variable {n : ℕ}

def original (i : I n) (t : Node n) : Obj n :=
  if t.right then twist i t.j t.factor else t.factor

theorem original_kind (i : I n) (t : Node n) :
    kind (original i t) = kind t.factor := by
  unfold original; split <;> simp

theorem original_ok (i : I n) (t : Node n) :
    ok (original i t) ↔ ok t.factor := by
  unfold original
  split
  · constructor
    · intro h; simpa using twist_ok i t.j h
    · exact twist_ok i t.j
  · rfl

theorem original_out (i : I n) (t : Node n) :
    (original i t).2 = outside i t.j t.right t.factor.2 := by
  unfold original outside
  split <;> rfl

theorem original_product (i : I n) (t : Node n) :
    (if t.right then (original i t).1 * swap i t.j else swap i t.j * (original i t).1)
      = t.product i := by
  unfold original
  by_cases h : t.right = true
  · simp [h,twist,Node.product,mul_assoc]
  · simp [h,Node.product]

structure Term (n : ℕ) where
  edge : Bool
  right : Bool
  j : I n
  flags : Finset (I n)
  item : Raw n

namespace Term
instance : Fintype (Term n) :=
  Fintype.ofInjective (fun u => (u.edge,u.right,u.j,u.flags,u.item)) (by
    rintro ⟨e,r,j,f,o⟩ ⟨e',r',j',f',o'⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl)

def side (i : I n) (t : Term n) : P n :=
  let u := swap i t.j
  let p := t.item.2.1.1
  let q := t.item.2.2.1
  if t.edge then
    if t.right then p*q*u else p*u*q
  else if t.right then p*u*q else u*(p*q)

def total (i : I n) (t : Term n) := grade t.item + loss i t.flags
def sign (i : I n) (t : Term n) := t.item.1 ^^ (neg t.right t.flags ^^ odd (peak i))
def admiss (a b : Kind) (i : I n) (t : Term n) : Prop :=
  i ≠ t.j ∧ i ∉ t.flags ∧ t.j ∉ t.flags ∧ valid a b t.item
def other (t : Term n) := if t.edge then t.item.2.1 else t.item.2.2
def cut (i : I n) (t : Term n) : Node n :=
  let x := if t.edge then t.item.2.2 else t.item.2.1
  ⟨t.j,t.right,t.flags,if t.right then twist i t.j x else x⟩
def glue (i : I n) (edge tag : Bool) (y : Obj n) (u : Node n) : Term n :=
  ⟨edge,u.right,u.j,u.flags,
    tag,if edge then (y,original i u) else (original i u,y)⟩

theorem cut_glue (i : I n) (e s : Bool) (y : Obj n) (u : Node n) :
    (glue i e s y u).cut i = u := by
  rcases u with ⟨j,r,F,p⟩
  cases e <;> cases r <;> simp [glue,cut,original]

theorem other_glue (i : I n) (e s : Bool) (y : Obj n) (u : Node n) :
    (glue i e s y u).other = y := by
  cases e <;> rfl

theorem glue_cut (i : I n) (t : Term n) :
    glue i t.edge t.item.1 t.other (t.cut i) = t := by
  rcases t with ⟨e,r,j,F,s,p,q⟩
  cases e <;> cases r <;> simp [glue,cut,original,other]

theorem glue_side (i : I n) (e s : Bool) (y : Obj n) (u : Node n) :
    (glue i e s y u).side i =
      if e then y.1 * (u.product i) else (u.product i) * y.1 := by
  have h := original_product i u
  cases e <;> by_cases r : u.right = true <;>
    simp only [glue,side,r,if_true,if_false,Bool.false_eq_true] at h ⊢ <;>
    simp only [← h,mul_assoc]

theorem glue_total (i : I n) (e s : Bool) (y : Obj n) (u : Node n) :
    (glue i e s y u).total i = u.expense i + mass y.2 := by
  cases e <;> simp [glue,total,grade,original_out,Node.expense] <;> omega

theorem glue_sign (i : I n) (e s : Bool) (y : Obj n) (u : Node n) :
    (glue i e s y u).sign i = (s ^^ (u.bit ^^ odd (peak i))) := rfl

theorem glue_admiss (a b : Kind) (i : I n) (e s : Bool) (y : Obj n) (u : Node n) :
    (glue i e s y u).admiss a b i ↔
      u.admiss i ∧ ok y ∧
       (if e then (kind y,kind u.factor) else (kind u.factor,kind y)) = order a b s := by
  cases e <;> simp [admiss,glue,valid,original_ok,original_kind,Node.admiss] <;> tauto

def step (i : I n) (t : Term n) : Term n :=
  glue i t.edge t.item.1 t.other ((t.cut i).switch i)

variable {a b : Kind} {i : I n} {t : Term n}
theorem step_properties (h : t.admiss a b i) :
    (t.step i).admiss a b i ∧ (t.step i).side i = t.side i ∧
    (t.step i).total i = t.total i ∧ (t.step i).sign i = !t.sign i ∧
    (t.step i).step i = t := by
  have h' := h
  rw [← glue_cut i t,glue_admiss] at h'
  have u := Node.records h'.1
  let v := t.cut i
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold step
    rw [glue_admiss,u.2.1]
    exact ⟨u.1,h'.2⟩
  · unfold step
    rw [glue_side,u.2.2.1]
    exact (glue_side _ _ _ _ _).symm.trans (congrArg (side i) (glue_cut i t))
  · unfold step
    rw [glue_total,u.2.2.2.1]
    exact (glue_total _ _ _ _ _).symm.trans (congrArg (total i) (glue_cut i t))
  · have w := (glue_sign i t.edge t.item.1 t.other v).symm.trans
      (congrArg (sign i) (glue_cut i t))
    unfold step
    rw [glue_sign,u.2.2.2.2,← w]
    unfold v
    cases t.item.1 <;> cases (t.cut i).bit <;> cases odd (peak i) <;> rfl
  · unfold step
    rw [cut_glue,other_glue,Node.switch_sq h'.1]
    exact glue_cut i t

def inside (t : Term n) : Prop := t.edge ≠ t.right
def middle (t : Term n) := {t with edge := !t.edge, right := !t.right}

theorem inner_properties (h : t.inside) (i : I n) :
    t.middle.inside ∧ t.middle.side i = t.side i ∧ t.middle.sign i = !t.sign i := by
  rcases t with ⟨e,r,j,F,s,p,q⟩
  cases e <;> cases r <;> simp [inside,middle,side,sign,neg] at h ⊢

variable (a b : Kind) (i : I n) (d : ℕ) (h : P n)
abbrev Space := {t : Term n // t.admiss a b i ∧ t.side i = h ∧ t.total i = d}
abbrev Outer := {x : Space a b i d h // x.val.edge = x.val.right}

def whole : Pair (fun x : Space a b i d h => x.val.sign i) where
  act x := ⟨x.val.step i,(step_properties x.property.1).1,
    (step_properties x.property.1).2.1.trans x.property.2.1,
    (step_properties x.property.1).2.2.1.trans x.property.2.2⟩
  square x := Subtype.ext (step_properties x.property.1).2.2.2.2
  flip x := (step_properties x.property.1).2.2.2.1

def inner : Pair (fun x : {x : Space a b i d h // ¬x.val.edge = x.val.right} =>
    x.val.val.sign i) where
  act x := by
    have p := inner_properties x.property i
    exact ⟨⟨x.val.val.middle,x.val.property.1,p.2.1.trans x.val.property.2.1,
      x.val.property.2.2⟩,p.1⟩
  square x := by
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val.middle.middle = x.val.val
    simp [middle]
  flip x := (inner_properties x.property i).2.2

def external : Pair (fun x : Outer a b i d h => x.val.val.sign i) :=
  (whole a b i d h).keep (fun x => x.val.edge = x.val.right) (inner a b i d h)

end Term
#print axioms Term.step_properties
#print axioms Term.inner_properties
#print axioms Term.external
end Mark
end SupportedSwap
