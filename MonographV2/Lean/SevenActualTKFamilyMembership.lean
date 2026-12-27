import SevenActualJointResidualIndicator
namespace ChapterSixVolume
attribute [local irreducible] originalPrefixBad37 actualTKFamily
theorem actualTKFamily_notMem (n k:ℕ) (sγ sΔ t κ:ℝ) (z:Fin 37→ℝ)
    (h:z∉actualTKFamily n k sγ sΔ (t,κ)) :
    z∉originalPrefixBad37 (n+1) k (sγ*t^2) (sΔ*t*κ) := by
  simp only [actualTKFamily] at h
  exact h
#print axioms actualTKFamily_notMem
end ChapterSixVolume
