module
public import Crossing
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The concrete crossing and Jucys star commutator tests on all symmetric
groups of positive order of the underlying labelled alphabet. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Symmetric
open Crossing Eliminate Equiv Finset
open scoped Classical

abbrev Point (n : ℕ) := Fin (n+1)
abbrev G (n : ℕ) := Perm (Fin (n+1))
variable {n : ℕ}
def adj (s : Fin n) : G n := swap s.castSucc s.succ
def val (w : List (Fin n)) : G n := eval adj w

theorem generate (g : G n) : ∃ w, val w = g := by
  let U : Submonoid (G n) :=
    { carrier := {f | ∃ w, val w = f}
      one_mem' := ⟨[],rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
        exact ⟨u++v,eval_append adj u v⟩ }
  have h : Submonoid.closure (Set.range (@adj n)) ≤ U := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨s,rfl⟩
    exact ⟨[s],by simp [val,eval]⟩
  have ht : Submonoid.closure (Set.range (@adj n)) = ⊤ :=
    Perm.mclosure_swap_castSucc_succ n
  rw [ht] at h
  exact h (show g ∈ (⊤ : Submonoid (G n)) from trivial)

theorem crossed (a b : Fin (n+1)) (lt : a < b) (w : List (Fin n))
    (rev : (val w)⁻¹ b < (val w)⁻¹ a) :
    ∃ u s v, w=u++(s::v) ∧ val u s.castSucc = a ∧ val u s.succ = b := by
  induction w using List.reverseRecOn with
  | nil =>
    have h : b < a := by simpa [val,eval] using rev
    exact False.elim (lt_asymm lt h)
  | append_singleton w s ih =>
    by_cases h : (val w)⁻¹ b < (val w)⁻¹ a
    · obtain ⟨u,t,v,e,p,q⟩ := ih h
      exact ⟨u,t,v++[s],by simp [e],p,q⟩
    have hc : val (w++[s]) = val w * adj s := by
      simp [val,eval_append,eval]
    rw [hc,mul_inv_rev,Perm.mul_apply,Perm.mul_apply] at rev
    simp only [adj,swap_inv,swap_apply_def] at rev
    have hh : (val w)⁻¹ a = s.castSucc ∧ (val w)⁻¹ b = s.succ := by
      have nxt : s.succ.val = s.castSucc.val + 1 := rfl
      split_ifs at rev <;> omega
    exact ⟨w,s,[],rfl,by rw [← hh.1]; exact (val w).apply_symm_apply a,by rw [← hh.2]; exact (val w).apply_symm_apply b⟩

theorem cross (w : List (Fin n)) (hw : val w ≠ 1) :
    ∃ u s v, w=u++(s::v) ∧ val w (val u s.castSucc) = val u s.succ := by
  let g := val w
  let M := univ.filter fun a => g a ≠ a
  have hn : M.Nonempty := by
    by_contra h
    apply hw
    apply Equiv.ext
    intro i
    by_contra ne
    exact h ⟨i,mem_filter.mpr ⟨mem_univ i,ne⟩⟩
  let a := M.min' hn
  have ha : g a ≠ a := (mem_filter.mp (M.min'_mem hn)).2
  have least (b) (hb : g b ≠ b) : a ≤ b :=
    M.min'_le _ (mem_filter.mpr ⟨mem_univ b,hb⟩)
  have h1 : a < g a := lt_of_le_of_ne (least _ (fun e => ha (g.injective e))) ha.symm
  have inv : g (g⁻¹ a) = a := g.apply_symm_apply _
  have ne : a ≠ g⁻¹ a := fun h => ha ((congrArg g h).trans inv)
  have h2 : a < g⁻¹ a := lt_of_le_of_ne (least _ (fun e => ne (inv.symm.trans e))) ne
  have rev : g⁻¹ (g a) < g⁻¹ a := by
    change g.symm (g a) < _
    rw [g.symm_apply_apply]
    exact h2
  obtain ⟨u,s,v,e,p,q⟩ := crossed _ _ h1 w rev
  exact ⟨u,s,v,e,by rw [p,q]⟩

def L (i : Fin (n+1)) (x : G n → ℤ) (g : G n) := ∑ j ∈ Iio i, x (swap i j * g)
def R (i : Fin (n+1)) (x : G n → ℤ) (g : G n) := ∑ j ∈ Iio i, x (g * swap i j)
def Good (x : G n → ℤ) := (∀ g, x g⁻¹ = -x g) ∧ (∀ i g, R i x g = L i x g)

/-- Move a permutation through a star on a support it preserves. -/
theorem commuteAt (i : Fin (n+1)) (p : G n) (fix : p i = i)
    (set : ∀ j, j < i ↔ p j < i) (x : G n → ℤ) :
    L i (pull p x) = pull p (L i x) := by
  funext g
  unfold L pull
  apply sum_equiv p
  · intro j; simpa using set j
  · intro j _
    rw [← mul_assoc,mul_swap_eq_swap_mul,fix,mul_assoc]

theorem commuteStar (i j : Fin (n+1)) (x : G n → ℤ) : L i (L j x) = L j (L i x) := by
  suffices ∀ a b : Fin (n+1), a < b → L a (L b x) = L b (L a x) by
    rcases lt_trichotomy i j with h | h | h
    · exact this i j h
    · rw [h]
    · exact (this j i h).symm
  intro a b h
  funext g
  change ∑ c ∈ Iio a, L b x (swap a c * g) = _
  calc
    _ = ∑ c ∈ Iio a, L b (pull (swap a c) x) g := by
      apply sum_congr rfl
      intro c hc
      have cl := mem_Iio.mp hc
      have fix : swap a c b = b := swap_apply_of_ne_of_ne h.ne.symm (lt_trans cl h).ne.symm
      have set : ∀ j, j < b ↔ swap a c j < b := by
        intro j; rw [swap_apply_def]; split_ifs <;> omega
      exact congrFun (commuteAt b _ fix set x).symm g
    _ = _ := by
      simp only [L,pull]
      rw [sum_comm]

theorem stable : Stable (@Good n) where
  zero := by simp [Good,L,R]
  add := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro g; dsimp only; rw [a,c]; ring
    · intro i g
      simp only [L,R,sum_add_distrib]
      exact congrArg₂ (·+·) (b i g) (d i g)
  neg := by
    rintro x ⟨a,b⟩
    constructor
    · intro g; dsimp only; rw [a]
    · intro i g
      simp only [L,R,sum_neg_distrib]
      exact congrArg Neg.neg (b i g)

theorem preserve (i : Fin (n+1)) (x) (h : Good x) : Good (L i x) := by
  constructor
  · intro g
    rw [← h.2 i g]
    unfold L R
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simpa only [mul_inv_rev,swap_inv] using h.1 (g * swap i j)
  · intro j g
    calc
      _ = L i (R j x) g := by
        simp only [L,R,mul_assoc]
        rw [sum_comm]
      _ = L j (L i x) g := by rw [funext (h.2 j),commuteStar]

theorem next_set (s : Fin n) : Iio s.succ = insert s.castSucc (Iio s.castSucc) := by
  ext j
  have nxt : s.succ.val = s.castSucc.val + 1 := rfl
  simp only [mem_Iio,mem_insert]
  omega

theorem adjacentLow (s : Fin n) (x : G n → ℤ) (g) :
    L s.castSucc (pull (adj s) x) g = L s.succ x (adj s*g) - x g := by
  have eq : L s.castSucc (pull (adj s) x) g =
      ∑ j ∈ Iio s.castSucc, x (swap s.succ j * (adj s*g)) := by
    apply sum_congr rfl
    intro j hj
    have lt := mem_Iio.mp hj
    have fix : adj s j = j := swap_apply_of_ne_of_ne lt.ne (lt_trans lt Fin.castSucc_lt_succ).ne
    have a : adj s s.castSucc = s.succ := swap_apply_left _ _
    unfold pull
    rw [← mul_assoc,mul_swap_eq_swap_mul,a,fix,mul_assoc]
  rw [eq]
  unfold L
  rw [next_set,sum_insert (by simp),swap_comm s.succ s.castSucc]
  change _ = x (adj s * (adj s * g)) + _ - x g
  have e : adj s * (adj s*g) = g := swap_mul_self_mul _ _ _
  rw [e,add_comm (x g),add_sub_cancel_right]

theorem adjacentHigh (s : Fin n) (x : G n → ℤ) (g) :
    L s.succ (pull (adj s) x) g = L s.castSucc x (adj s*g) + x g := by
  change ∑ j ∈ Iio s.succ, x (adj s * (swap s.succ j * g)) = _
  rw [next_set,sum_insert (by simp),swap_comm s.succ s.castSucc]
  have e : adj s * (adj s*g) = g := swap_mul_self_mul _ _ _
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have lt := mem_Iio.mp hj
    have fix : adj s j = j := swap_apply_of_ne_of_ne lt.ne (lt_trans lt Fin.castSucc_lt_succ).ne
    have a : adj s s.succ = s.castSucc := swap_apply_right _ _
    rw [← mul_assoc,mul_swap_eq_swap_mul,a,fix,mul_assoc]
  · exact congrArg x e

theorem through (s : Fin n) (i : Fin (n+1)) :
    ∃ a : ℤ, ∀ x, L i (pull (adj s) x) =
      fun g => pull (adj s) (L (adj s i) x) g + a*x g := by
  by_cases left : i = s.castSucc
  · subst i
    refine ⟨-1,fun x => ?_⟩
    funext g
    have e : adj s s.castSucc = s.succ := swap_apply_left _ _
    rw [e,adjacentLow]
    simp only [pull,neg_one_mul,sub_eq_add_neg]
  by_cases right : i = s.succ
  · subst i
    refine ⟨1,fun x => ?_⟩
    funext g
    have e : adj s s.succ = s.castSucc := swap_apply_right _ _
    rw [e,adjacentHigh,one_mul]
    rfl
  have fix : adj s i = i := swap_apply_of_ne_of_ne left right
  have set : ∀ j, j < i ↔ adj s j < i := by
    have nxt : s.succ.val = s.castSucc.val + 1 := rfl
    intro j
    unfold adj; rw [swap_apply_def]; split_ifs <;> omega
  refine ⟨0,fun x => ?_⟩
  simp only [commuteAt i _ fix set x,fix,zero_mul,add_zero]

theorem symmetric (i : Fin (n+1)) (x y : G n → ℤ) :
    dot (L i x) y = dot x (L i y) := by
  simp only [dot,L,sum_mul,mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := Iio i) (f := fun g j => x g * y (swap i j * g))]
  apply sum_congr rfl
  intro j _
  apply Fintype.sum_bijective (fun g : G n => swap i j * g)
    (Function.Involutive.bijective (swap_mul_involutive i j))
  intro g
  simp

def D (s : Fin n) (x : G n → ℤ) (g) := L s.castSucc x g - L s.succ x g

theorem symmetricD (s : Fin n) (x y : G n → ℤ) :
    dot (D s x) y = dot x (D s y) := by
  have a := symmetric s.castSucc x y
  have b := symmetric s.succ x y
  unfold dot at a b
  simp only [dot,D,sub_mul,mul_sub,sum_sub_distrib]
  rw [a,b]

theorem trivial (s : Fin n) (x) (h : ∀ g, D s x g = 0) : ∀ g, x g = 0 := by
  have anti (g) : D s (pull (adj s) x) g = (-2)*x g := by
    have a := h (adj s * g)
    unfold D at *
    rw [adjacentLow,adjacentHigh]
    omega
  have e := symmetricD s (pull (adj s) x) x
  simp only [dot,anti,h,mul_zero,sum_const_zero,mul_assoc,← mul_sum] at e
  have z : (∑ g, x g*x g) = 0 := (mul_eq_zero.mp e).resolve_left (by decide)
  have nn : ∀ g ∈ univ, 0 ≤ x g * x g := fun g _ => mul_self_nonneg _
  intro g
  have eg := (sum_eq_zero_iff_of_nonneg nn).mp z g (mem_univ _)
  exact (mul_eq_zero.mp eg).elim id id

theorem inject (s : Fin n) : Function.Injective (D s) := by
  intro x y e
  have z : ∀ g, D s (fun k => x k - y k) g = 0 := by
    intro g
    have h := congrFun e g
    simp only [D,L,sum_sub_distrib] at *
    omega
  exact funext fun g => sub_eq_zero.mp (trivial s _ z g)

def system (n : ℕ) : System (G n) (Fin n) (Fin (n+1)) where
  swap := adj
  left := Fin.castSucc
  right := Fin.succ
  move g := g
  id_move _ := rfl
  cat _ _ _ := rfl
  generate := generate
  cross := cross
  Good := Good
  stable := stable
  skew_one := by
    intro x hx
    have h := hx.1 1
    rw [inv_one] at h
    omega
  L := L
  linear := by intros; funext g; simp only [L,mul_sum]
  plus := by intros; funext g; simp only [L,sum_add_distrib]
  inv := preserve
  comm := by
    intro i x hx g
    rw [← hx.2]
    simp only [L,R,pull,mul_one]
  through := through
  inj := inject

theorem starRank (x : G n → ℤ) (skew : ∀ g, x g⁻¹ = -x g)
    (stars : ∀ i g, R i x g = L i x g) (g : G n) : x g = 0 :=
  (system n).rank x ⟨skew,stars⟩ g

#print axioms generate
#print axioms cross
#print axioms commuteStar
#print axioms preserve
#print axioms through
#print axioms inject
#print axioms starRank
end SupportedSwap.Symmetric
