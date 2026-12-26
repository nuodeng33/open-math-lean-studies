module

public import StructureCompetition.SemiGeometry.Images
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic

/-! Turn a finite polynomial sign table from Chapter 7 into a Borel certificate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace RankCompetition

theorem semi_measurableSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : E → Prop} (hp : Semi P) : MeasurableSet {x | P x} := by
  classical
  obtain ⟨S,T,h⟩ := (finite_table P).mp hp
  let : MeasurableSpace Bool := ⊤
  have test (p : E → Prop) [DecidablePred p] (hm : MeasurableSet {x | p x}) :
      Measurable (fun x => decide (p x)) := by
    rw [show (fun x => decide (p x)) = (fun x => if p x then true else false) by
      funext x; by_cases h : p x <;> simp [h]]
    exact Measurable.ite hm measurable_const measurable_const
  have hm : Measurable (table S) := by
    apply Measurable.of_eval
    intro p
    have hc : Continuous (fun x => point x p.val) :=
      poly_continuous (f := p.val.val) p.val.property
    unfold table
    refine Measurable.prodMk ?_ ?_
    · exact test _ (isOpen_lt continuous_const hc).measurableSet
    · exact test _ (isOpen_lt hc continuous_const).measurableSet
  rw [show {x | P x} = table S ⁻¹' (T : Set _) by ext x;exact h x]
  exact hm T.finite_toSet.measurableSet

theorem poly_prod {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {z : ι → E → ℝ} (h : ∀ i ∈ s, IsPoly (z i)) :
    IsPoly (fun x => ∏ i ∈ s, z i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty];exact .const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end RankCompetition
