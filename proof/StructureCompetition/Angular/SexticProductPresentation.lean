module
public import StructureCompetition.Angular.WeightedOptimization

/-! The product is a single real homogeneous polynomial map on a connected
space of dimension 2s, and its binary optimum is an actual presentation minimum. -/
@[expose] public section
namespace StructureCompetition.Angular
open RealProjection SemiGeometry Set Topology
open scoped ENNReal
noncomputable section

theorem sextic_product_polynomial (η : ℝ) (s : ℕ) : PMap (sexticProduct η s) := by
  classical
  have h i : PMap (fun x : Fin s → ℂ =>
      LinearMap.single (R:=ℝ) (φ:=fun _ : Fin s => ℂ) i (sextic η (x i))) :=
    (PMap.linear _).comp ((sextic_planar η).polynomial.comp (PMap.proj i))
  convert PMap.sum Finset.univ (fun i _ => h i) using 1
  funext x
  exact (LinearMap.sum_single_apply (fun _ : Fin s => ℂ) (sexticProduct η s x)).symm

theorem sextic_product_space (η : ℝ) (s : ℕ) :
    Module.finrank ℝ (Fin s → ℂ) = 2*s ∧
    IsConnected (univ : Set (Fin s → ℂ)) ∧
    PMap (sexticProduct η s) ∧
    ∀ t : ℝ, ∀ x, sexticProduct η s (t • x) = t^6 • sexticProduct η s x := by
  refine ⟨?_,isConnected_univ,sextic_product_polynomial _ _,?_⟩
  · simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  intro t x
  exact funext (fun i => (sextic_planar η).scale t (x i))

theorem sextic_product_semialgebraic_minimum {η : ℝ} (he : 0<η) {s : ℕ} (hs : 0<s)
    (p : ℝ≥0∞) [Fact (1≤p)] :
    let F : (Fin s → ℂ) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ sexticProduct η s
    let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
    ∃ h : BinaryOutputs (sextic η), ∀ j ≥1,
      IsLeast (robustCosts id F K j) (W (h.wordBox p) K j) ∧
      IsLeast (stableCosts id F K j) (W (h.wordBox p) K j) := by
  dsimp only
  let F : (Fin s → ℂ) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ sexticProduct η s
  let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have hc : Continuous F :=
    (PiLp.homeomorph p _).symm.continuous.comp
      (continuous_pi fun i => (sextic_planar η).continuous.comp (continuous_apply i))
  have hf : PMap F :=
    (PMap.linear (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin s => ℂ)).symm.toLinearEquiv.toLinearMap).comp
      (sextic_product_polynomial _ _)
  obtain ⟨h,_,_⟩ := sextic_binary_sharp he
  refine ⟨h,fun j hj => ?_⟩
  have eq := h.lp_optimization hs p hj
  change W_M F K j = _ at eq
  exact eq ▸ least_errors IsEmbedding.id hc (polynomial_id_diagram hf) (isCompact_sphere ..)
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hj

#print axioms sextic_product_space
#print axioms sextic_product_semialgebraic_minimum
end
end StructureCompetition.Angular
