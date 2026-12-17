module

public import MAISSelectionTaylorRemainder
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

/-! The centered logit tensor of each closed gate mask is genuinely quadratic. -/
open scoped BigOperators
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionTaylorRemainder

namespace MAIS.SelectionFaceTaylor

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

abbrev Tensor (G : Type*) := G → G → G → ℝ

def mixed (b : GateMask I G) (p q : Params I G) (a c d : G) : ℝ :=
  ∑ i, (if b i a c then p.1 i a + p.2.1 i c else 0) * q.2.2 i d

def mixedLinear (b : GateMask I G) : Params I G →ₗ[ℝ] Params I G →ₗ[ℝ] Tensor G := by
  refine LinearMap.mk₂ ℝ (mixed b) ?_ ?_ ?_ ?_
  · intro p q r
    funext a c d
    simp only [mixed, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases b i a c <;> simp [add_mul, add_left_comm, add_assoc]
  · intro s p q
    funext a c d
    simp only [mixed, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases b i a c <;> simp [smul_eq_mul, mul_assoc, add_mul, mul_add]
  · intro p q r
    funext a c d
    simp [mixed, mul_add, Finset.sum_add_distrib]
  · intro s p q
    funext a c d
    simp only [mixed, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def centerTensor : Tensor G →ₗ[ℝ] Tensor G where
  toFun z a c d := center (z a c) d
  map_add' p q := by
    funext a c d
    simp [center, mean, Finset.sum_add_distrib, add_div]
    ring
  map_smul' s p := by
    funext a c d
    simp [center, mean, smul_eq_mul, ← Finset.mul_sum]
    ring

def centeredMixedLinear (b : GateMask I G) :
    Params I G →ₗ[ℝ] Params I G →ₗ[ℝ] Tensor G :=
  LinearMap.mk₂ ℝ (fun p q => centerTensor (mixedLinear b p q))
    (by intro p q r; simp) (by intro s p q; simp)
    (by intro p q r; simp) (by intro s p q; simp)

/-- Continuity of a curried bilinear map follows from finite-dimensionality of the inputs. -/
def centeredBilinear (b : GateMask I G) : Params I G →L[ℝ] Params I G →L[ℝ] Tensor G :=
  let toCLM := (LinearMap.toContinuousLinearMap :
    (Params I G →ₗ[ℝ] Tensor G) ≃ₗ[ℝ] Params I G →L[ℝ] Tensor G).toLinearMap
  (toCLM.comp (centeredMixedLinear b)).toContinuousLinearMap

omit [Group G] in
theorem quadratic_centeredBilinear (b : GateMask I G) (p : Params I G) :
    quadratic (centeredBilinear b) p = fun a c d => center (frozenLogits b p a c) d := by
  rfl

omit [Group G] in
/-- The centered-logit representation is exact for the true logits of every
compatible mask, including masks with tied gates. -/
theorem centeredBilinear_agrees (b : GateMask I G) (p : Params I G) (hb : ClosedAt b p) :
    quadratic (centeredBilinear b) p = fun a c d => center (rawLogits p a c) d := by
  rw [quadratic_centeredBilinear, frozen_eq_raw b p hb]

def tableLoss (z : Tensor G) : ℝ := tableMean fun a b => crossEntropy (z a b) (a*b)

/-- The loss derivative remainder for an actual frozen centered-logit tensor. -/
theorem exists_centered_face_remainder (b : GateMask I G) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ p : Params I G, ‖quadratic (centeredBilinear b) p‖ < r →
      ‖fderiv ℝ (tableLoss ∘ quadratic (centeredBilinear b)) p -
        fderiv ℝ ((fderiv ℝ tableLoss 0) ∘ quadratic (centeredBilinear b)) p‖ ≤
          K * ‖p‖ * ‖quadratic (centeredBilinear b) p‖ :=
  exists_relative_remainder_bound (centeredBilinear b) tableLoss contDiff_tableLoss

#print axioms quadratic_centeredBilinear
#print axioms centeredBilinear_agrees
#print axioms exists_centered_face_remainder

end
end MAIS.SelectionFaceTaylor
