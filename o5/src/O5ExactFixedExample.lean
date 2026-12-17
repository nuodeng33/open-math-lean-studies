module

public import O5ExactCutoff

@[expose] public section

/-! No type-class or unspecified measure input remains for the published
finite-cutoff example: Fin 1 hidden coordinate, the actual 512-element
field and its SL₂, with independent standard Gaussian seed coordinates.
The law is independent even of which state sequence is examined. -/
open Set MeasureTheory Filter Topology MAIS.SelectionLaw MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
open scoped MatrixGroups
namespace MAIS.O5Regular
noncomputable section

abbrev ExampleGroup := SL(2,MAIS.O5SL2.F512)
local instance : Fintype ExampleGroup := Fintype.ofFinite _
local instance : DecidableEq ExampleGroup := Classical.decEq _

theorem example_every_time (activation : Bool)
    (state : MAIS.SelectionAllOff.Seed (Fin 1) ExampleGroup → ℝ → Params (Fin 1) ExampleGroup)
    (t : ℝ) :
    law (MAIS.SelectionAllOff.law (I:=Fin 1) (G:=ExampleGroup) 1) (1/200 : ℝ)
      (fun seed => spectralWeight (labelOf ExampleGroup)
        (Subtype.val : Species ExampleGroup → _)
        (physicalCentered activation (state seed t))) = Measure.dirac ∅ := by
  let μ := MAIS.SelectionAllOff.law (I:=Fin 1) (G:=ExampleGroup) 1
  haveI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (MAIS.SelectionGaussianSupport.iidGaussian
      (Fin 3 × Fin 1 × ExampleGroup) 1))
  exact SL2_F512_finite_cutoff_law μ activation (fun seed => state seed t)

theorem example_limiting_event (activation : Bool)
    (state : MAIS.SelectionAllOff.Seed (Fin 1) ExampleGroup → ℝ → Params (Fin 1) ExampleGroup)
    (event : Set (Set (Key ExampleGroup))) :
    Filter.Tendsto (fun t : ℝ => law (MAIS.SelectionAllOff.law (I:=Fin 1) (G:=ExampleGroup) 1)
      (1/200 : ℝ) (fun seed => spectralWeight (labelOf ExampleGroup)
        (Subtype.val : Species ExampleGroup → _)
        (physicalCentered activation (state seed t))) event) Filter.atTop
      (𝓝 (Measure.dirac ∅ event)) := by
  simp only [example_every_time]
  exact tendsto_const_nhds

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.example_every_time
#print axioms MAIS.O5Regular.example_limiting_event
