import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

def jointFamily (F : X → Set Y) : Set (X × Y) := {p | p.2 ∈ F p.1}

def jointFamilyIndicator (F : X → Set Y) (p : X × Y) : ℝ≥0∞ :=
  (jointFamily F).indicator (fun _ => 1) p

theorem jointFamilyIndicator_section (F : X → Set Y) (x : X) (z : Y) :
    jointFamilyIndicator F (x,z) = (F x).indicator (fun _ => 1) z := by
  by_cases h : z ∈ F x
  · have hm : (x,z) ∈ jointFamily F := h
    unfold jointFamilyIndicator
    rw [Set.indicator_of_mem hm,Set.indicator_of_mem h]
  · have hm : (x,z) ∉ jointFamily F := h
    unfold jointFamilyIndicator
    rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem h]

theorem jointFamily_measurable_pullback [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (F : Z → Set Y) (g : X → Z) (hF : MeasurableSet (jointFamily F)) (hg : Measurable g) :
    MeasurableSet (jointFamily (fun x => F (g x))) := by
  exact hF.preimage (hg.comp measurable_fst |>.prodMk measurable_snd)

theorem jointFamilyIndicator_measurable [MeasurableSpace X] [MeasurableSpace Y]
    (F : X → Set Y) (hF : MeasurableSet (jointFamily F)) : Measurable (jointFamilyIndicator F) :=
  measurable_const.indicator hF

#print axioms jointFamilyIndicator_section
#print axioms jointFamily_measurable_pullback
#print axioms jointFamilyIndicator_measurable
end
end ChapterSixVolume
