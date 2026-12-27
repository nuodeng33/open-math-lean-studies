import SevenRounding
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- Exact normalized floor-product bound for the shared 2^36 denominator.
This includes the weighted G update, which is not a probability and may exceed 1. -/
theorem scale_floorProduct_add (U p g w v a : ℕ) (hU : 0<U) :
    scaleNat U ((g*v+w*a*p)/U) ≤
      scaleNat U g * scaleNat U v + (w:ℝ)*scaleNat U a*scaleNat U p := by
  have h : ((g*v+w*a*p)/U)*U≤g*v+w*a*p := Nat.div_mul_le_self _ _
  have hh : ((((g*v+w*a*p)/U:ℕ):ℝ)*(U:ℝ)) ≤ (g:ℝ)*v+w*a*p := by exact_mod_cast h
  have hu : (0:ℝ)<U := by exact_mod_cast hU
  unfold scaleNat
  apply (div_le_iff₀ hu).mpr
  have h2 : ((((g*v+w*a*p)/U:ℕ):ℝ)) ≤ ((g:ℝ)*v+w*a*p)/U := (le_div_iff₀ hu).mpr hh
  calc
    _ ≤ ((g:ℝ)*v+w*a*p)/U := h2
    _ = _ := by field_simp

theorem scale_floorProduct (U p v : ℕ) (hU : 0<U) :
    scaleNat U (p*v/U) ≤ scaleNat U p*scaleNat U v := by
  simpa [scaleNat] using scale_floorProduct_add U 0 p 0 v 0 hU

def roundedUpdate (U w r s : ℕ) (pg : ℕ×ℕ) : ℕ×ℕ :=
  (pg.1*roundedP U r s/U,
   (pg.2*roundedP U r s+w*roundedA U r s*pg.1)/U)

theorem roundedUpdate_bound (U w r s : ℕ) (pg : ℕ×ℕ) (p g : ℝ) (hU : 0<U)
    (hp : scaleNat U pg.1≤p) (hg : scaleNat U pg.2≤g) :
    scaleNat U (roundedUpdate U w r s pg).1 ≤ p*sectionLower (scaleNat U r) (scaleNat U s) ∧
    scaleNat U (roundedUpdate U w r s pg).2 ≤ g*sectionLower (scaleNat U r) (scaleNat U s)+
      (w:ℝ)*anchorLower (scaleNat U r) (scaleNat U s)*p := by
  have hp0 := scaleNat_nonneg U pg.1
  have hg0 := scaleNat_nonneg U pg.2
  have hP := roundedP_bound U r s hU
  have hA := roundedA_bound U r s hU
  constructor
  · apply (scale_floorProduct U pg.1 (roundedP U r s) hU).trans
    exact mul_le_mul hp hP (scaleNat_nonneg _ _) (hp0.trans hp)
  · apply (scale_floorProduct_add U pg.1 pg.2 w (roundedP U r s) (roundedA U r s) hU).trans
    exact add_le_add (mul_le_mul hg hP (scaleNat_nonneg _ _) (hg0.trans hg))
      (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hp hp0
        (mul_nonneg (by positivity) ((scaleNat_nonneg _ _).trans hA)))

#print axioms scale_floorProduct_add
#print axioms roundedUpdate_bound
end
end ChapterSixVolume
