import MatchGateIdeal

namespace MatchGate
variable {R : Type*} [CommRing R]

theorem improve {I J : Ideal R} {φ h : R} (hI : I ≤ Ring.jacobson R)
    (hh : 2*h = 1) (hi : φ-1 ∈ I) (hj : φ-1 ∈ J) :
    ∃ w : R, IsUnit w ∧ φ*w^2-1 ∈ J*I := by
  let w := 1-h*(φ-1)
  have hu : w - 1 ∈ I := by
    convert I.neg_mem (I.mul_mem_left h hi) using 1
    unfold w
    ring
  refine ⟨w,unit_cut hI hu,?_⟩
  have he : φ*w^2-1 = (φ*h^2-2*h)*((φ-1)*(φ-1)) := by
    unfold w
    linear_combination -(φ-1)*hh
  rw [he]
  exact (J*I).mul_mem_left _ (Ideal.mul_mem_mul hj hi)

theorem sharpen {I : Ideal R} {φ B h : R} (hI : I ≤ Ring.jacobson R)
    (hh : 2*h = 1) (hi : φ-1 ∈ I) (hb : B=1 ∨ B ∈ I) (hs : SqMod φ B)
    (m : ℕ) :
    ∃ w : R, IsUnit w ∧ φ*w^2-1 ∈ principal B * I^m ∧ φ*w^2-1 ∈ I := by
  induction m with
  | zero =>
    rw [pow_zero,mul_one]
    rcases hb with rfl|hB
    · refine ⟨1,isUnit_one,?_,?_⟩
      · rw [principal,Ideal.span_singleton_one]; exact Submodule.mem_top
      · simpa using hi
    obtain ⟨s,hu,h⟩ := hs
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
    have hx : φ*w^2-1 ∈ principal B := by
      convert (principal B).mul_mem_right (w^2) h using 1
      rw [sub_mul,← mul_pow,hw,one_pow]
    have hle : principal B ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hB)
    exact ⟨w,(IsUnit.mul_iff.mp (hw.symm ▸ isUnit_one)).2,hx,hle hx⟩
  | succ m ih =>
    obtain ⟨w,hu,hj,hv⟩ := ih
    obtain ⟨x,hx,hk⟩ := improve hI hh hv hj
    refine ⟨w*x,hu.mul hx,?_,?_⟩
    · rw [pow_succ,← mul_assoc,mul_pow,← mul_assoc]
      exact hk
    · rw [mul_pow,← mul_assoc]
      exact Ideal.mul_le_right hk

end MatchGate
