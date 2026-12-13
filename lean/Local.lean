module
public import Weighted

/-! A normalized single-factor term is paired by either toggling its side
or exchanging the two deletions from one enlarged supported permutation. -/
@[expose] public section
noncomputable section
namespace SupportedSwap.Mark
open Equiv Finset
open scoped Classical
variable {n : ℕ}

structure Node (n : ℕ) where
  j : I n
  right : Bool
  flags : Finset (I n)
  factor : Obj n

namespace Node
def admiss (i : I n) (t : Node n) :=
  i ≠ t.j ∧ i ∉ t.flags ∧ t.j ∉ t.flags ∧ ok t.factor
def mixed (i : I n) (t : Node n) := ¬(i ∈ t.factor.2 ↔ t.j ∈ t.factor.2)
def old (i : I n) (t : Node n) : Bool := marked t.factor.2 i
def product (i : I n) (t : Node n) := swap i t.j * t.factor.1
def expense (i : I n) (t : Node n) :=
  mass (outside i t.j t.right t.factor.2) + loss i t.flags
def bit (t : Node n) := neg t.right t.flags
end Node

structure Bundle (n : ℕ) where
  w : P n
  D : Finset (I n)
  B : Finset (I n)

namespace Bundle
def active (i : I n) (a : Bundle n) :=
  a.w i ≠ i ∧ Covers a.w (fun x => x ∈ a.D) ∧ i ∉ a.B

def pick (i : I n) (a : Bundle n) (e : Bool) : I n :=
  if e then a.w.symm i else a.w i

def part (i : I n) (a : Bundle n) (e : Bool) : Obj n :=
  (swap i (a.pick i e) * a.w, a.D.erase (if e then a.pick i e else i))

def build (i : I n) (a : Bundle n) (e : Bool) : Node n :=
  ⟨a.pick i e, e ^^ marked a.B (a.pick i e),a.B.erase (a.pick i e),a.part i e⟩

variable {i : I n} {a : Bundle n}
theorem base (h : a.active i) : i ∈ a.D := by
  by_contra no
  exact h.1 (h.2.1 i no)
theorem other (h : a.active i) (e : Bool) : i ≠ a.pick i e := by
  cases e
  · exact h.1.symm
  · exact fun u => h.1 ((congrArg a.w u).trans (a.w.apply_symm_apply _))
theorem marked_other (h : a.active i) (e : Bool) : a.pick i e ∈ a.D := by
  by_contra no
  have f := h.2.1 _ no
  cases e
  · exact other h false (a.w.injective f).symm
  · exact other h true ((a.w.apply_symm_apply i).symm.trans f)

theorem part_ok (h : a.active i) (e : Bool) : ok (a.part i e) := by
  intro x hx
  by_cases eq : x = (if e then a.pick i e else i)
  · subst x
    cases e
    · change swap i (a.w i) (a.w i) = i
      exact swap_apply_right _ _
    · change swap i (a.w.symm i) (a.w (a.w.symm i)) = a.w.symm i
      rw [a.w.apply_symm_apply,swap_apply_left]
  have out : x ∉ a.D := fun v => hx (mem_erase.mpr ⟨eq,v⟩)
  have ne : x ≠ i := fun u => out (u.symm ▸ base h)
  have nj : x ≠ a.pick i e := fun u => out (u.symm ▸ marked_other h e)
  change swap i (a.pick i e) (a.w x) = x
  rw [h.2.1 x out,swap_apply_of_ne_of_ne ne nj]

theorem part_conj (h : a.active i) :
    twist i (a.w.symm i) (a.part i false) = a.part i true := by
  apply Prod.ext
  · apply Equiv.ext
    intro x
    change swap i (a.w.symm i)
        (swap i (a.w i) (a.w (swap i (a.w.symm i) x))) =
      swap i (a.w.symm i) (a.w x)
    have q := erase_conjugate a.w i x
    simp only [eraseAt,Equiv.trans_apply,a.w.apply_symm_apply] at q
    rw [swap_comm (a.w.symm i) i] at q
    exact q
  · change move i (a.w.symm i) (a.D.erase i) = a.D.erase (a.w.symm i)
    ext x
    rw [mem_move,mem_erase,mem_erase]
    have z := erase_marks h.2.1 h.1 (swap i (a.w.symm i) x)
    simpa only [swap_apply_self,and_comm] using z

theorem kind_agree (h : a.active i) (e : Bool) :
    kind (a.part i (!e)) = kind (a.part i e) := by
  have eq : kind (a.part i true) = kind (a.part i false) :=
    (congrArg kind (part_conj h)).symm.trans (twist_kind _ _ _)
  cases e
  · exact eq
  · exact eq.symm

theorem legal (h : a.active i) (e : Bool) : (a.build i e).admiss i := by
  refine ⟨other h e,?_,?_,part_ok h e⟩
  · exact fun v => h.2.2 (mem_erase.mp v).2
  · exact notMem_erase _ _

theorem different (h : a.active i) (e : Bool) : (a.build i e).mixed i := by
  have hi := base h
  have hj := marked_other h e
  have ne := other h e
  change ¬(i ∈ a.D.erase (if e then a.pick i e else i) ↔
       a.pick i e ∈ a.D.erase (if e then a.pick i e else i))
  cases e <;> simp [hi,hj,ne,ne.symm]

theorem old (h : a.active i) (e : Bool) : (a.build i e).old i = e := by
  have hi := base h
  have ne := other h e
  change marked (a.D.erase (if e then a.pick i e else i)) i = e
  cases e <;> simp [marked,hi,ne]

theorem expense (h : a.active i) (e : Bool) :
    (a.build i e).expense i + cost i = mass a.D + loss i a.B :=
  mixed_mass _ _ _ _ (base h) (marked_other h e) e
theorem bit (i : I n) (a : Bundle n) (e : Bool) :
    (a.build i e).bit = (e ^^ odd a.B) := erase_sign _ _ _
theorem product (i : I n) (a : Bundle n) (e : Bool) :
    (a.build i e).product i = a.w := swap_mul_self_mul _ _ _
end Bundle

namespace Node
def encode (i : I n) (t : Node n) : Bundle n :=
  ⟨t.product i,insert i (insert t.j t.factor.2),
    if t.old i ^^ t.right then insert t.j t.flags else t.flags⟩

variable {i : I n} {t : Node n}

theorem active (v : t.admiss i) (h : t.mixed i) : (t.encode i).active i := by
  refine ⟨?_,?_,?_⟩
  · by_cases p : i ∈ t.factor.2
    · have q : t.j ∉ t.factor.2 := fun q => h (iff_of_true p q)
      have e : t.product i t.j = i := by
        change swap i t.j (t.factor.1 t.j) = i
        rw [v.2.2.2 _ q,swap_apply_right]
      exact fun z => v.1 ((t.product i).injective (z.trans e.symm))
    · change swap i t.j (t.factor.1 i) ≠ i
      rw [v.2.2.2 _ p,swap_apply_left]
      exact v.1.symm
  · intro x out
    have hx : x ∉ insert i (insert t.j t.factor.2) := out
    simp only [mem_insert,not_or] at hx
    change swap i t.j (t.factor.1 x) = x
    rw [v.2.2.2 _ hx.2.2,swap_apply_of_ne_of_ne hx.1 hx.2.1]
  · change i ∉ (if t.old i ^^ t.right then insert t.j t.flags else t.flags)
    split <;> simp [v.1,v.2.1]

theorem picked (v : t.admiss i) (h : t.mixed i) :
    (t.encode i).pick i (t.old i) = t.j := by
  by_cases p : i ∈ t.factor.2
  · have out : t.j ∉ t.factor.2 := fun q => h (iff_of_true p q)
    have e : t.old i = true := by simp [old,marked,p]
    rw [e]
    change (t.product i).symm i = t.j
    apply (t.product i).injective
    rw [(t.product i).apply_symm_apply]
    change i = swap i t.j (t.factor.1 t.j)
    rw [v.2.2.2 _ out,swap_apply_right]
  · have e : t.old i = false := by simp [old,marked,p]
    rw [e]
    change swap i t.j (t.factor.1 i) = t.j
    rw [v.2.2.2 _ p,swap_apply_left]

theorem rebuild (v : t.admiss i) (h : t.mixed i) :
    (t.encode i).build i (t.old i) = t := by
  have pj := picked v h
  have f : marked (t.encode i).B t.j = (t.old i ^^ t.right) := by
    unfold marked encode
    cases t.old i <;> cases t.right <;> simp [v.2.2.1]
  have fl : (t.encode i).B.erase t.j = t.flags := by
    unfold encode
    split <;> simp [v.2.2.1]
  have em : (t.encode i).D.erase (if t.old i then t.j else i) = t.factor.2 := by
    ext x
    have ne := v.1
    unfold encode old marked
    unfold mixed at h
    by_cases u : x=i
    · subst x; by_cases p : i ∈ t.factor.2 <;> simp_all
    by_cases q : x=t.j
    · subst x; by_cases p : i ∈ t.factor.2 <;> simp_all
    by_cases p : i ∈ t.factor.2 <;> simp [u,q,p]
  have p : swap i t.j * (t.encode i).w = t.factor.1 := swap_mul_self_mul _ _ _
  unfold Bundle.build Bundle.part
  rw [pj,f,fl,em,p]
  have b : (t.old i ^^ (t.old i ^^ t.right)) = t.right := by
    cases t.old i <;> cases t.right <;> rfl
  rw [b]

theorem retract {a : Bundle n} (h : a.active i) (e : Bool) :
    (a.build i e).encode i = a := by
  have p := Bundle.base h
  have q := Bundle.marked_other h e
  have ee : insert i (insert (a.pick i e)
      (a.D.erase (if e then a.pick i e else i))) = a.D := by
    ext x
    by_cases f : x=i
    · subst x; simp [p]
    by_cases g : x=a.pick i e
    · subst x; simp [q]
    cases e <;> simp [f,g]
  unfold encode
  rw [Bundle.product,Bundle.old h]
  change Bundle.mk a.w _ (if e ^^ (e ^^ marked a.B (a.pick i e)) then
    insert (a.pick i e) (a.B.erase (a.pick i e)) else a.B.erase (a.pick i e)) = a
  have b : (e ^^ (e ^^ marked a.B (a.pick i e))) = marked a.B (a.pick i e) := by
    cases marked a.B (a.pick i e) <;> cases e <;> rfl
  rw [b]
  change Bundle.mk a.w (insert i (insert (a.pick i e)
    (a.D.erase (if e then a.pick i e else i)))) _ = a
  rw [ee]
  by_cases mem : a.pick i e ∈ a.B
  · simp [marked,mem]
  · simp [marked,mem]

def switch (i : I n) (t : Node n) : Node n :=
  if t.mixed i then (t.encode i).build i (!(t.old i))
  else { t with right := !t.right }

theorem switch_sq (v : t.admiss i) : (t.switch i).switch i = t := by
  have et : switch i t = if t.mixed i then (t.encode i).build i (!(t.old i)) else
      {t with right := !t.right} := rfl
  by_cases h : t.mixed i
  · have act := active v h
    rw [et,if_pos h,switch,if_pos (Bundle.different act _),
      retract act,Bundle.old act,Bool.not_not,rebuild v h]
  · rw [et,if_neg h,switch]
    split
    · next c => exact False.elim (h c)
    · simp

theorem records (v : t.admiss i) :
    (t.switch i).admiss i ∧ kind (t.switch i).factor = kind t.factor ∧
    (t.switch i).product i = t.product i ∧ (t.switch i).expense i = t.expense i ∧
    (t.switch i).bit = !t.bit := by
  by_cases h : t.mixed i
  · have act := active v h
    rw [switch,if_pos h]
    refine ⟨Bundle.legal act _,?_,Bundle.product _ _ _,?_,?_⟩
    · exact (Bundle.kind_agree act _).trans
        (congrArg (fun u => kind u.factor) (rebuild v h))
    · apply Nat.add_right_cancel (m := cost i)
      rw [Bundle.expense act]
      exact (Bundle.expense act (t.old i)).symm.trans
        (congrArg (fun u => u.expense i + cost i) (rebuild v h))
    · have k := Bundle.bit i (t.encode i) (t.old i)
      rw [rebuild v h] at k
      rw [Bundle.bit,k]
      cases t.old i <;> cases odd (t.encode i).B <;> rfl
  · rw [switch,if_neg h]
    have eq : i ∈ t.factor.2 ↔ t.j ∈ t.factor.2 := not_not.mp h
    refine ⟨v,rfl,rfl,?_,?_⟩
    · simp [expense,outside,unchanged i t.j t.factor.2 eq]
    · simp only [bit,neg]
      cases t.right <;> cases odd t.flags <;> rfl
end Node
#print axioms Bundle.part_conj
#print axioms Node.rebuild
#print axioms Node.retract
#print axioms Node.switch_sq
#print axioms Node.records
end SupportedSwap.Mark
