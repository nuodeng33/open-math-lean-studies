import BlockTraceOrder
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace BlockTrace

variable {R : Type*} [CommRing R] {w : R}

theorem first_term (hw : Small w) (s : Finset ℕ) (f : ℕ → R) (l : ℕ → ℕ)
    (ht : ∀ i ∈ s, At w (l i) (f i)) {i : ℕ} (hi : i ∈ s)
    (hl : ∀ j ∈ s, i ≠ j → l i < l j) :
    At w (l i) (∑ j ∈ s, f j) := by
  rw [← Finset.add_sum_erase s f hi]
  apply at_ext hw (ht i hi)
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact at_dvd (ht j hj) (hl j hj (Ne.symm hne))

theorem simultaneous {s : Finset ℕ} (hw : Small w) (hs : s.Nonempty)
    (f g : ℕ → R) (l : ℕ → ℕ) (inj : ∀ i ∈ s, ∀ j ∈ s, l i = l j → i=j)
    (hh : ∀ i ∈ s, At w (l i) (f i) ∧ At w (l i) (g i)) :
    ∃ r, At w r (∑ j ∈ s, f j) ∧ At w r (∑ j ∈ s, g j) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s l hs
  have h : ∀ j ∈ s, i ≠ j → l i < l j := fun j hj hij =>
    lt_of_le_of_ne (hm j hj) (fun he => hij (inj _ hi _ hj he))
  exact ⟨_, first_term hw s f l (fun j hj => (hh j hj).1) hi h,
    first_term hw s g l (fun j hj => (hh j hj).2) hi h⟩

end BlockTrace
