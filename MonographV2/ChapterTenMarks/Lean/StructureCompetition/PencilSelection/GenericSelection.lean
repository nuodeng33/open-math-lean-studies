module

public import StructureCompetition.PencilSelection.IndividualCosts

/-!
# The generic lower endpoint with the original selection rules

PENCIL-SELECTION.md §4. A single proper algebraic exception in the
43 target coordinates suffices. Outside it all but finitely many
admissible tail parameters work, and every sufficiently negative
parameter works.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection MeasureTheory ThreeShared

def centeredFrom (y : SeedVector) : ℝ[X] :=
  X^44+∑ j : Fin 43, C (y j)*X^j.val

theorem centeredFrom_spec (y : SeedVector) :
    centered44 (centeredFrom y) ∧ lowTarget (centeredFrom y) = y := by
  let f : ℝ[X] := ∑ j : Fin 43, C (y j)*X^j.val
  have hd : f.natDegree ≤ 42 := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have he : f.natDegree < (X^44:ℝ[X]).natDegree := by rw [natDegree_X_pow];omega
  refine ⟨⟨(monic_X_pow _).add_of_left (degree_lt_degree he),
    (natDegree_add_eq_left_of_natDegree_lt he).trans (natDegree_X_pow _),?_⟩,?_⟩
  · change (X^44+f).coeff 43=0
    rw [coeff_add,coeff_X_pow,ite_eq_right (by decide),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 43),zero_add]
  funext i
  rw [lowTarget,centeredFrom,coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add,
    ← lcoeff_apply,map_sum,Finset.sum_eq_single i]
  · rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
  simp

theorem generic_selection :
    ∃ g : SeedVector → ℝ, IsPoly g ∧ (∀ᵐ y ∂volume, g y ≠ 0) ∧
      IsOpen {y | g y ≠ 0} ∧ Dense {y | g y ≠ 0} ∧
      ∀ Y : ℝ[X], centered44 Y → g (lowTarget Y) ≠ 0 →
        (fiveExceptions Y).Finite ∧ ∀ᶠ d in atBot,
          (chosenPrefix Y d).d = d ∧
          OptimalPlane Y (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) (chosenOld Y d) := by
  obtain ⟨g,hg,ha,he⟩ := five_exceptions_finite
  refine ⟨g,hg,ha,isOpen_ne_fun (polynomial_continuous hg) continuous_const,
    Measure.dense_of_ae ha,fun Y hy hn => ⟨he _ hn,?_⟩⟩
  filter_upwards [exclude_five_tail hy (he _ hn)] with d hd
  exact ⟨hd.1.quartic,hd.1.optimal hd.2⟩

theorem generic_individual_and_shared :
    ∀ᵐ y ∂(volume : Measure SeedVector),
      ∃ (P : Prefix) (F G w : ℝ[X]), OptimalPlane (centeredFrom y) P F G w ∧
        IndividualCosts (P.plane F G) ∧ CommonCosts 6 (P.plane F G) ∧
        coefficients F ∉ closure (degreeOutputs 5 24) ∧
        (∀ R, TwoRules P F G R ∧ FiniteArcs P F G R) ∧ ¬OnePositionRule P F G := by
  obtain ⟨g,_,ha,_,_,he⟩ := generic_selection
  filter_upwards [ha] with y hy
  obtain ⟨hc,hv⟩ := centeredFrom_spec y
  obtain ⟨d,_,hd⟩ := (he _ hc (by rwa [hv])).2.exists
  exact ⟨_,_,_,_,hd,hd.individual_bounds,hd.costs,
    fun h => hd.first_outside (first_closure hd.recipe.standard.deg1 h),
    fun R => ⟨hd.rules R,(hd.rules R).arcs⟩,hd.necessary⟩

end
end StructureCompetition.PencilSelection
