module
public import Eliminate
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Choose

/-! In an invariant subspace, injective maps are surjective up to clearing
denominators. A direct integer argument avoiding a basis choice. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Eliminate
open Finset
open scoped Classical
variable {V : Type}

theorem triangular [Fintype V] (S : Finset V) (u v : ℕ → V → ℤ)
    (support : ∀ n, ∀ i ∉ S, u n i = 0)
    (diag : ∀ n, dot (u n) (v n) ≠ 0)
    (strict : ∀ n m, m < n → dot (u n) (v m) = 0) : False := by
  induction S using Finset.strongInductionOn generalizing u v with
  | _ S ih =>
    have nz : ∃ k, u 0 k ≠ 0 := by
      by_contra! e
      exact diag 0 (by simp [dot,e])
    obtain ⟨k,hk⟩ := nz
    have mem : k ∈ S := by_contra fun h => hk (support 0 k h)
    let a := u 0 k
    let b := dot (u 0) (v 0)
    let U (n : ℕ) := comb a (u (n+1)) (u (n+1) k) (u 0)
    let W (n : ℕ) := comb b (v (n+1)) (dot (u 0) (v (n+1))) (v 0)
    have pair (n m) : dot (U n) (W m) = a * (b * dot (u (n+1)) (v (m+1))) := by
      unfold U W
      rw [left,right,right,strict (n+1) 0 (Nat.succ_pos n)]
      unfold b; ring
    apply ih (S.erase k) (erase_ssubset mem) U W
    · intro n i hi
      by_cases eq : i=k
      · simp [U,comb,eq,a,mul_comm]
      · have out : i ∉ S := fun h => hi (mem_erase.mpr ⟨eq,h⟩)
        simp [U,comb,support _ i out]
    · intro n
      rw [pair]
      exact mul_ne_zero hk (mul_ne_zero (diag 0) (diag _))
    · intro n m h
      rw [pair, strict _ _ (Nat.succ_lt_succ h), mul_zero, mul_zero]

structure Closed (T : (V → ℤ) → V → ℤ) (P : (V → ℤ) → Prop) : Prop where
  inv : ∀ x, P x → P (T x)
  linear : ∀ a x, T (fun i => a*x i) = fun i => a*(T x i)
  plus : ∀ x y, T (fun i => x i + y i) = fun i => T x i + T y i
  inj : Function.Injective T

variable {T : (V → ℤ) → V → ℤ} {P : (V → ℤ) → Prop}
def imageAt (T : (V → ℤ) → V → ℤ) (P : (V → ℤ) → Prop) (n : ℕ) (x : V → ℤ) :=
  ∃ y, P y ∧ T^[n] y = x

theorem Closed.scale (c : Closed T P) (n : ℕ) (a : ℤ) (x) :
    T^[n] (fun i => a*x i) = fun i => a*T^[n] x i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,c.linear,Function.iterate_succ_apply']

theorem Closed.add (c : Closed T P) (n : ℕ) (x y) :
    T^[n] (fun i => x i + y i) = fun i => T^[n] x i + T^[n] y i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,c.plus]
    simp only [Function.iterate_succ_apply']

theorem Closed.stable (c : Closed T P) (s : Stable P) (n : ℕ) :
    Stable (imageAt T P n) where
  zero := by
    refine ⟨_,s.zero,?_⟩
    simpa only [zero_mul] using c.scale n 0 (fun _ => 0)
  add := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,s.add hx hy,c.add _ _ _⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,s.neg hx,by simpa using c.scale n (-1) x⟩

theorem Closed.range (c : Closed T P) {x} (hx : P x)
    (n m : ℕ) (h : m < n) : imageAt T P (m+1) (T^[n] x) := by
  have sub : ∀ j, P (T^[j] x) := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact c.inv _ ih
  refine ⟨_,sub (n-(m+1)),?_⟩
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le h]

/-- Every vector in a stable additive subgroup has a nonzero multiple
in the image of an injective operator preserving that subgroup. -/
theorem ontoAux [Fintype V] (c : Closed T P) (s : Stable P) {x} (hx : P x) :
    ∃ a : ℤ, 0 < a ∧ ∃ y, P y ∧ T y = fun i => a*x i := by
  by_contra bad
  have witnesses (n : ℕ) :
      ∃ z, dot (T^[n] x) z ≠ 0 ∧ ∀ y, imageAt T P (n+1) y → dot y z = 0 := by
    by_contra no
    have orth : ∀ z, (∀ i ∉ univ, z i = 0) →
        (∀ y, imageAt T P (n+1) y → dot y z = 0) → dot (T^[n] x) z = 0 := by
      intro z _ test
      by_contra neq
      exact no ⟨z,neq,test⟩
    obtain ⟨a,ha,_,⟨u,hu,rfl⟩,e⟩ :=
      separation univ _ (c.stable s (n+1)) _ orth
    apply bad
    refine ⟨a,ha,u,hu,?_⟩
    apply c.inj.iterate n
    rw [c.scale]
    exact funext fun i => e i (mem_univ i)
  choose v diag orth using witnesses
  exact triangular univ (fun n => T^[n] x) v (by simp) diag
    (fun n m h => orth m _ (c.range hx n m h))

#print axioms triangular
#print axioms ontoAux
end SupportedSwap.Eliminate
