module
public import SwitchPath
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Supported permutations, their declared fixed points, the exact
factorization fibers and the ternary code of union and intersection.
A type is recorded as size of the declared set and the nontrivial
cycle multiset; the remaining declared points are one-cycles. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Mark
open Equiv Finset
open scoped Classical

abbrev I (n : ℕ) := Fin n
abbrev P (n : ℕ) := Perm (I n)
abbrev Obj (n : ℕ) := P n × Finset (I n)
abbrev Kind := ℕ × Multiset ℕ
variable {n : ℕ}

def ok (p : Obj n) := Covers p.1 (fun x => x ∈ p.2)
def kind (p : Obj n) : Kind := (p.2.card,p.1.cycleType)
def rev (p : Obj n) : Obj n := (p.1⁻¹,p.2)
def move (i j : I n) (X : Finset (I n)) := X.map (swap i j).toEmbedding
def twist (i j : I n) (p : Obj n) : Obj n :=
  (swap i j * p.1 * swap i j,move i j p.2)

@[simp] theorem rev_rev (p : Obj n) : rev (rev p) = p := by simp [rev]
@[simp] theorem rev_kind (p : Obj n) : kind (rev p) = kind p := by
  simp [kind,rev,Perm.cycleType_inv]
theorem rev_ok {p : Obj n} (hp : ok p) : ok (rev p) := by
  intro x hx
  exact (congrArg p.1.symm (hp x hx)).symm.trans (p.1.symm_apply_apply x)

@[simp] theorem mem_move (i j x : I n) (X : Finset (I n)) :
    x ∈ move i j X ↔ swap i j x ∈ X := mem_map_equiv

@[simp] theorem move_move (i j : I n) (X : Finset (I n)) :
    move i j (move i j X) = X := by
  ext x
  simp

theorem unchanged (i j : I n) (X : Finset (I n)) (h : i ∈ X ↔ j ∈ X) :
    move i j X = X := by
  ext x
  rw [mem_move]
  by_cases e : x=i
  · subst x; simpa using h.symm
  by_cases f : x=j
  · subst x; simpa using h
  rw [swap_apply_of_ne_of_ne e f]

@[simp] theorem twist_twist (i j : I n) (p : Obj n) :
    twist i j (twist i j p) = p := by simp [twist,mul_assoc]

@[simp] theorem twist_kind (i j : I n) (p : Obj n) :
    kind (twist i j p) = kind p := by
  have hc : (swap i j * p.1 * swap i j).cycleType = p.1.cycleType :=
    Perm.cycleType_conj (σ := p.1) (τ := swap i j)
  simp [kind,twist,move,hc]

theorem twist_ok (i j : I n) {p : Obj n} (hp : ok p) : ok (twist i j p) := by
  intro x hx
  have out : swap i j x ∉ p.2 := fun h => hx ((mem_move _ _ _ _).mpr h)
  change swap i j (p.1 (swap i j x)) = x
  rw [hp _ out,swap_apply_self]

def cost (i : I n) := 3^i.val
def mass (S : Finset (I n)) := ∑ i ∈ S, cost i
def hits (S : Finset (I n)) (i : I n) : ℕ := if i ∈ S then 1 else 0
def code (a : I n → ℕ) : ℕ := ∑ i, a i * 3^i.val

theorem cost_mono : StrictMono (@cost n) := by
  intro a b h
  exact Nat.pow_lt_pow_right (by decide) h

theorem cost_pair (X Y : Finset (I n)) :
    mass X + mass Y = code (fun i => hits X i + hits Y i) := by
  have h (T : Finset (I n)) : mass T = ∑ i, hits T i * 3^i.val := by
    simp [mass,cost,hits,ite_mul]
  rw [h X,h Y,← sum_add_distrib]
  simp only [code,add_mul]

theorem split_code (a : I (n+1) → ℕ) :
    code a = a 0 + 3 * code (fun i : I n => a i.succ) := by
  unfold code
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem inject_code (a b : I n → ℕ) (ha : ∀ i, a i ≤ 2) (hb : ∀ i, b i ≤ 2)
    (h : code a = code b) : a=b := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [split_code,split_code] at h
    have a0 := ha 0
    have b0 := hb 0
    have e := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (by omega)
    funext i
    cases i using Fin.cases with
    | zero => omega
    | succ i => exact congrFun e i

theorem exact_marks (X Y U V : Finset (I n)) :
    mass X + mass Y = mass U + mass V ↔ X ∪ Y = U ∪ V ∧ X ∩ Y = U ∩ V := by
  rw [cost_pair,cost_pair]
  have max2 (S T : Finset (I n)) (i : I n) : hits S i + hits T i ≤ 2 := by
    unfold hits
    split_ifs <;> decide
  constructor
  · intro h
    have e := inject_code _ _ (max2 X Y) (max2 U V) h
    constructor <;> ext i <;> have z := congrFun e i <;>
      by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;>
      by_cases c : i ∈ U <;> by_cases d : i ∈ V <;>
      simp [hits,a,b,c,d] at z ⊢
  · rintro ⟨h,k⟩
    congr 1
    funext i
    have p : i ∈ X ∪ Y ↔ i ∈ U ∪ V := by rw [h]
    have q : i ∈ X ∩ Y ↔ i ∈ U ∩ V := by rw [k]
    by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;>
      by_cases c : i ∈ U <;> by_cases d : i ∈ V <;>
      simp [hits,a,b,c,d] at p q ⊢

abbrev Raw (n : ℕ) := Bool × Obj n × Obj n
def order (a b : Kind) (h : Bool) := if h then (a,b) else (b,a)
def valid (a b : Kind) (o : Raw n) := ok o.2.1 ∧ ok o.2.2 ∧
  (kind o.2.1,kind o.2.2) = order a b o.1
def prod (o : Raw n) := o.2.1.1 * o.2.2.1
def grade (o : Raw n) := mass o.2.1.2 + mass o.2.2.2
def objects (a b : Kind) (d : ℕ) (g : P n) :=
  { o : Raw n // valid a b o ∧ prod o = g ∧ grade o = d }
def tag (a b : Kind) (d : ℕ) (g : P n) (o : objects a b d g) := o.val.1
instance (a b : Kind) (d : ℕ) (g : P n) : Fintype (objects a b d g) := by
  unfold objects
  infer_instance

def inverse (o : Raw n) : Raw n := (!o.1,rev o.2.2,rev o.2.1)
theorem inverse_valid {a b : Kind} {o : Raw n} (h : valid a b o) :
    valid a b (inverse o) := by
  refine ⟨rev_ok h.2.1,rev_ok h.1,?_⟩
  have he := congrArg Prod.swap h.2.2
  rcases o with ⟨s,x,y⟩
  cases s <;> simpa [inverse,order] using he

def inversion (a b : Kind) (d : ℕ) (g : P n) :
    objects a b d g ≃ objects a b d g⁻¹ where
  toFun o := ⟨inverse o.val, inverse_valid o.property.1, by
    simpa [prod,inverse,rev,mul_inv_rev] using congrArg Inv.inv o.property.2.1,by
    simpa [grade,inverse,rev,add_comm] using o.property.2.2⟩
  invFun o := ⟨inverse o.val, inverse_valid o.property.1, by
    have h := congrArg Inv.inv o.property.2.1
    simpa [prod,inverse,rev,mul_inv_rev] using h,by
    simpa [grade,inverse,rev,add_comm] using o.property.2.2⟩
  left_inv := by intro o; apply Subtype.ext; simp [inverse]
  right_inv := by intro o; apply Subtype.ext; simp [inverse]

def Fac (g : P n) (Z : Finset (I n)) (a b : Kind) :=
  {o : Obj n × Obj n // ok o.1 ∧ ok o.2 ∧ (kind o.1,kind o.2) = (a,b) ∧
    o.1.1 * o.2.1 = g ∧ o.1.2 ∪ o.2.2 = univ ∧ o.1.2 ∩ o.2.2 = Z}

def degree (Z : Finset (I n)) := mass (univ : Finset (I n)) + mass Z

theorem boundary_marks (X Y Z : Finset (I n)) :
    mass X + mass Y = degree Z ↔ X ∪ Y = univ ∧ X ∩ Y = Z := by
  have a : univ ∪ Z = univ := by ext; simp
  have b : univ ∩ Z = Z := by ext; simp
  simpa only [degree,a,b] using exact_marks X Y univ Z

def specialize (g : P n) (Z : Finset (I n)) (a b : Kind) (s : Bool) :
    Fac g Z (order a b s).1 (order a b s).2 ≃
      { o : objects a b (degree Z) g // tag a b (degree Z) g o = s } where
  toFun o := ⟨⟨(s,o.val),by
    obtain ⟨hx,hy,t,e,m⟩ := o.property
    exact ⟨⟨hx,hy,t⟩,e,(boundary_marks _ _ _).mpr m⟩⟩,rfl⟩
  invFun o := ⟨o.val.val.2,by
    obtain ⟨⟨hx,hy,t⟩,e,m⟩ := o.val.property
    have hs : o.val.val.1 = s := o.property
    rw [hs] at t
    exact ⟨hx,hy,t,e,(boundary_marks _ _ _).mp m⟩⟩
  left_inv _ := rfl
  right_inv o := Subtype.ext (Subtype.ext (Prod.ext o.property.symm rfl))

#print axioms twist_kind
#print axioms exact_marks
#print axioms inversion
#print axioms specialize
end SupportedSwap.Mark
