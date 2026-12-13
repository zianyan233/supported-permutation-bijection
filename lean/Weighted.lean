module
public import Objects

/-! Replacing binomial degrees by nonnegative losses makes the grading
strict on nonleading terms. The flag at i and at the selected j is absent.
When j is filled the operator and support contributions account for each
other, exactly, also when the successor and predecessor coincide. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Mark
open Equiv Finset
open scoped Classical
variable {n : ℕ}

def takeCost (i : I n) (F : Finset (I n)) (k : I n) := if k ∈ F then cost k else cost i
def loss (i : I n) (F : Finset (I n)) :=
  ∑ k, (max (cost i) (cost k) - takeCost i F k)
def peak (i : I n) := univ.filter fun k => i < k

@[simp] theorem in_peak (i k : I n) : k ∈ peak i ↔ i < k := by simp [peak]
theorem max_take (i : I n) (F : Finset (I n)) (k : I n) :
    takeCost i F k ≤ max (cost i) (cost k) := by
  unfold takeCost
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem loss_zero (i : I n) (F : Finset (I n)) (hi : i ∉ F) :
    loss i F = 0 ↔ F = peak i := by
  constructor
  · intro h
    ext k
    rw [in_peak]
    have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun k =>
      max (cost i) (cost k) - takeCost i F k) (fun k _ => Nat.zero_le _)).mp h k (mem_univ _)
    rcases lt_trichotomy k i with lt | eq | gt
    · have strict := cost_mono lt
      simp only [takeCost,max_eq_left strict.le] at z
      split at z <;> simp_all [not_lt.mpr lt.le]; omega
    · subst k; simp [hi]
    · have strict := cost_mono gt
      simp only [takeCost,max_eq_right strict.le] at z
      split at z <;> simp_all; omega
  · intro eq; subst F
    unfold loss
    apply sum_eq_zero
    intro k _
    by_cases h : i < k
    · simp [takeCost,h,max_eq_right (cost_mono h).le]
    · simp [takeCost,h,max_eq_left (cost_mono.monotone (not_lt.mp h))]

theorem loss_marked (i j : I n) (F : Finset (I n)) (hi : i ∉ F)
    (hj : j ∉ F) (ne : i ≠ j) :
    loss i F = 0 ↔ j < i ∧ F = peak i := by
  rw [loss_zero i F hi]
  exact ⟨fun h => ⟨lt_of_le_of_ne (not_lt.mp (fun p => hj (h.symm ▸ (in_peak i j).mpr p)))
    ne.symm,h⟩,And.right⟩

theorem erase_flag (i j : I n) (F : Finset (I n)) :
    loss i (F.erase j) + cost i = loss i F + takeCost i F j := by
  let f := fun (T : Finset (I n)) (k : I n) => max (cost i) (cost k) - takeCost i T k
  have part : ∑ k ∈ univ.erase j, f (F.erase j) k =
      ∑ k ∈ univ.erase j, f F k := by
    apply sum_congr rfl
    intro k hk
    simp [f,takeCost,(mem_erase.mp hk).1]
  have spl (T) : loss i T = (∑ k ∈ univ.erase j, f T k) + f T j :=
    (sum_erase_add _ _ (mem_univ _)).symm
  rw [spl,spl F,part]
  have a : f (F.erase j) j = max (cost i) (cost j) - cost i := by
    simp [f,takeCost]
  have b : f F j = max (cost i) (cost j) - takeCost i F j := rfl
  rw [a,b]
  have c := max_take i F j
  have d := le_max_left (cost i) (cost j)
  omega

def marked (D : Finset (I n)) (k : I n) : Bool := decide (k ∈ D)
def odd (F : Finset (I n)) : Bool := decide (F.card % 2 = 1)
def neg (r : Bool) (F : Finset (I n)) := r ^^ odd F

theorem erase_sign (j : I n) (F : Finset (I n)) (e : Bool) :
    neg (e ^^ marked F j) (F.erase j) = (e ^^ odd F) := by
  by_cases h : j ∈ F
  · have card := card_erase_add_one h
    have mod : odd (F.erase j) = !(odd F) := by
      unfold odd
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      omega
    simp only [neg,mod,marked,decide_eq_true h]
    cases e <;> cases odd F <;> rfl
  · simp [neg,marked,h]

def outside (i j : I n) (r : Bool) (X : Finset (I n)) :=
  if r then move i j X else X

theorem erase_out (i j : I n) (D : Finset (I n)) (di : i ∈ D) (dj : j ∈ D)
    (e r : Bool) : outside i j r (D.erase (if e then j else i)) =
      D.erase (if e ^^ r then j else i) := by
  have mv (k : I n) : move i j (D.erase k) = D.erase (swap i j k) := by
    ext x
    rw [mem_move,mem_erase,mem_erase]
    have h : swap i j x ∈ D ↔ x ∈ D := by
      rw [← mem_move,unchanged i j D (iff_of_true di dj)]
    rw [h]
    have a : swap i j x ≠ k ↔ x ≠ swap i j k := by
      rw [← (swap i j).injective.ne_iff,swap_apply_self]
    rw [a]
  cases e <;> cases r <;> simp [outside,mv]

theorem mixed_mass (i j : I n) (D F : Finset (I n)) (di : i ∈ D) (dj : j ∈ D)
    (e : Bool) :
    mass (outside i j (e ^^ marked F j) (D.erase (if e then j else i))) +
      loss i (F.erase j) + cost i = mass D + loss i F := by
  rw [erase_out i j D di dj]
  have xor : (e ^^ (e ^^ marked F j)) = marked F j := by
    cases e <;> cases marked F j <;> rfl
  rw [xor]
  let k := if marked F j then j else i
  have cost_eq : cost k = takeCost i F j := by
    by_cases h : j ∈ F <;> simp [k,takeCost,marked,h]
  have mem : k ∈ D := by unfold k; split <;> assumption
  have eq : mass (D.erase k) + cost k = mass D := sum_erase_add D cost mem
  have a := erase_flag i j F
  change mass (D.erase k) + _ + _ = _
  omega

#print axioms loss_marked
#print axioms erase_sign
#print axioms mixed_mass
end SupportedSwap.Mark
