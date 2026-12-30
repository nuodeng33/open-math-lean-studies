import KSFinalRpLocal

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}

/-- Different central roots remain separated over a non-reduced test ring. -/
theorem separate {R : Type*} [CommRing R] [IsLocalRing R] {I : Type*} [Fintype I]
    {p : I → R → R} {s : I → R} (hs : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (hu : ∀ i x, IsUnit x → IsUnit (p i x)) (z : R) :
    (∏ i, p i (z-s i)) = 0 ↔ ∃ i, p i (z-s i) = 0 := by
  classical
  constructor
  · intro h
    have hex : ∃ i, ¬ IsUnit (z-s i) := by
      by_contra! hh
      have hm : IsUnit (∏ i, p i (z-s i)) := IsUnit.prod_univ_iff.mpr
        (fun i => hu _ _ (hh i))
      exact hm.ne_zero h
    obtain ⟨i,hi⟩ := hex
    have ho : IsUnit (∏ j ∈ (Finset.univ.erase i), p j (z-s j)) := by
      apply IsUnit.prod_iff.mpr
      intro j hj
      exact hu _ _ (other_unit (hs _ _ (Finset.mem_erase.mp hj).1.symm) hi)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
    exact ⟨i,ho.mul_left_eq_zero.mp h⟩
  · rintro ⟨i,hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ _) hi

theorem some_root {R : Type*} [CommRing R] [IsLocalRing R] {I : Type*} [Fintype I]
    {p : I → R → R} {s : I → R} (hs : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (hu : ∀ i x, IsUnit x → IsUnit (p i x)) :
    (∃ z, (∏ i, p i (z-s i)) = 0) ↔ ∃ i x, p i x = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := (separate hs hu z).mp hz
    exact ⟨i,z-s i,hi⟩
  · rintro ⟨i,x,hx⟩
    exact ⟨x+s i,(separate hs hu _).mpr ⟨i,by rw [add_sub_cancel_right,hx]⟩⟩

end RamifiedPattern
end
end KSFinal
