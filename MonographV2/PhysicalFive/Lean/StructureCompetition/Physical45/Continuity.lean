module

public import StructureCompetition.Physical45.Increment
public import Mathlib.Topology.Algebra.Polynomial

/-! NIL-PHYSICAL-44. Coefficientwise continuity through arbitrary finite linear functionals of ordinary polynomials. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter
open scoped Polynomial
noncomputable section

def buildLin : Ambient →ₗ[ℝ] ℝ[X] where
  toFun := make
  map_add' x y := by simp [make,add_mul,Finset.sum_add_distrib]
  map_smul' r x := by
    simp [make,smul_eq_C_mul,Finset.mul_sum,mul_assoc]

variable {X₀ : Type} [TopologicalSpace X₀] {x : X₀}
  {P : X₀ → Ambient} {u : X₀ → ℝ}

lemma continuous_entry (D : ℝ[X] →ₗ[ℝ] ℝ)
    (hp : ContinuousAt P x) : ContinuousAt (fun z => D (make (P z))) x :=
  ((D.comp buildLin).continuous_of_finiteDimensional.continuousAt).comp hp

lemma continuous_inc (D : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X])
    (hu : ContinuousAt u x) : ContinuousAt (fun z => D (inc p (u z))) x := by
  unfold inc
  apply continuous_entry
  apply continuousAt_pi.mpr
  intro i
  exact ((Polynomial.continuous (hasseDeriv i.val p).divX).continuousAt).comp hu

lemma continuous_at_sum {ι : Type} (s : Finset ι) (f : ι → X₀ → ℝ)
    (h : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun z => ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := x) (y := (0:ℝ)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma continuous_shifted (D : ℝ[X] →ₗ[ℝ] ℝ) (hu : ContinuousAt u x)
    (hp : ContinuousAt P x) :
    ContinuousAt (fun z => D (taylor (u z) (make (P z)))) x := by
  simp only [make,← smul_eq_C_mul,map_sum,map_smul,smul_eq_mul]
  apply continuous_at_sum Finset.univ (fun i z => P z i * D (taylor (u z) (X^i.val)))
  intro i
  apply (continuousAt_pi.mp hp i).mul
  have hi : (X^(i.val) : ℝ[X]).natDegree < 45 := by rw [natDegree_X_pow]; exact i.isLt
  simp only [translation hi,map_add,map_smul,smul_eq_mul]
  exact continuousAt_const.add (hu.mul (continuous_inc _ _ hu))

end
end StructureCompetition.Physical45
