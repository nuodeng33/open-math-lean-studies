import SevenRecurrence
import SevenVolumeArithmetic
namespace ChapterSixVolume

/-- This identifies the published arithmetic recurrence with the exact
conservative analytic recurrence, including the saturated p=a=1 branch. -/
theorem update_eq_roundedUpdate (j r s : ℕ) (pg : ℕ×ℕ) :
    update j r s pg = roundedUpdate U (44-j) r s pg := by
  rcases pg with ⟨p,g⟩
  unfold update roundedUpdate roundedA roundedP
  have hu : 0<U := by decide +kernel
  by_cases hr : U+s≤r
  · simp only [hr,ite_true]
    rw [Nat.mul_div_cancel _ hu]
    have he : g*U+(44-j)*U*p=(g+(44-j)*p)*U := by ring
    rw [he,Nat.mul_div_cancel _ hu]
  · simp only [hr,ite_false]
    by_cases hv : min r ((U+r-s)/2)=0
    · simp [hv]
    · simp [hv]

@[simp] theorem update_conservative (j r s : ℕ) (pg : ℕ×ℕ) (p g : ℝ)
    (hp : scaleNat U pg.1≤p) (hg : scaleNat U pg.2≤g) :
    scaleNat U (update j r s pg).1 ≤ p*sectionLower (scaleNat U r) (scaleNat U s) ∧
    scaleNat U (update j r s pg).2 ≤ g*sectionLower (scaleNat U r) (scaleNat U s)+
      ((44-j:ℕ):ℝ)*anchorLower (scaleNat U r) (scaleNat U s)*p := by
  rw [update_eq_roundedUpdate]
  exact roundedUpdate_bound U (44-j) r s pg p g (by decide +kernel) hp hg

#print axioms update_eq_roundedUpdate
#print axioms update_conservative
end ChapterSixVolume
