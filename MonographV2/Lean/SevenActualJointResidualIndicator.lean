import SevenGenericJointFamily
import SevenOriginalPrefixBad37Joint
open MeasureTheory Set
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 200000
attribute [local irreducible] originalPrefixBad37

/-- Keep the exact original failure family as the argument of a generic
joint indicator; the section identity is proved once for all set families. -/
def actualTKFamily (n k:ℕ) (sγ sΔ:ℝ) (p:ℝ×ℝ) : Set (Fin 37→ℝ) :=
  originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2)

def actualTKCellFamilyIndicator (n k:ℕ) (sγ sΔ:ℝ) (p:(ℝ×ℝ)×(Fin 37→ℝ)) : ℝ≥0∞ :=
  jointFamilyIndicator (actualTKFamily n k sγ sΔ) p

theorem actualTKFamily_joint_measurable (n k:ℕ) (sγ sΔ:ℝ) :
    MeasurableSet (jointFamily (actualTKFamily n k sγ sΔ)) := by
  let F : (ℝ×ℝ) → Set (Fin 37→ℝ) := fun q => originalPrefixBad37 (n+1) k q.1 q.2
  let g : (ℝ×ℝ) → (ℝ×ℝ) := fun q => (sγ*q.1^2,sΔ*q.1*q.2)
  have hF : MeasurableSet (jointFamily F) := originalPrefixBad37_joint_measurable (n+1) k
  have h1 : Measurable (fun q : ℝ×ℝ => sγ*q.1^2) := (measurable_fst.pow_const 2).const_mul _
  have h2 : Measurable (fun q : ℝ×ℝ => sΔ*q.1*q.2) := (measurable_fst.const_mul _).mul measurable_snd
  have hg : Measurable g := h1.prodMk h2
  exact jointFamily_measurable_pullback F g hF hg

theorem actualTKCellFamilyIndicator_measurable (n k:ℕ) (sγ sΔ:ℝ) :
    Measurable (actualTKCellFamilyIndicator n k sγ sΔ) :=
  jointFamilyIndicator_measurable (actualTKFamily n k sγ sΔ)
    (actualTKFamily_joint_measurable n k sγ sΔ)

theorem actualTKCellIndicator_eq (n k:ℕ) (sγ sΔ t κ:ℝ) (z:Fin 37→ℝ) :
    actualTKCellFamilyIndicator n k sγ sΔ ((t,κ),z) =
      (actualTKFamily n k sγ sΔ (t,κ)).indicator (fun _ : Fin 37→ℝ => (1:ℝ≥0∞)) z :=
  jointFamilyIndicator_section (actualTKFamily n k sγ sΔ) (t,κ) z

#print axioms actualTKFamily_joint_measurable
#print axioms actualTKCellFamilyIndicator_measurable
#print axioms actualTKCellIndicator_eq
end
end ChapterSixVolume
