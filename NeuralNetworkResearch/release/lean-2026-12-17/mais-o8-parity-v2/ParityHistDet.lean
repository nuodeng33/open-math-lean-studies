import ParityChartC3Setup

/-! At zero readout, the full graph-base Jacobian is triangular. This
identifies its true weight with the two-dimensional ideal Jacobian;
the off-diagonal longitudinal derivative need not be zero. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


theorem base_triangular_det (T : Endo) (U : Plane →L[ℝ] Plane)
    (h : ∀ v : Base, (T v).1 = v.1) (hu : ∀ x : Plane, (T (0,x)).2 = U x) :
    T.det = U.det := by
  let e := Module.Free.chooseBasis ℝ ℝ
  let f := Module.Free.chooseBasis ℝ Plane
  let A := (LinearMap.snd ℝ ℝ Plane).comp (T.toLinearMap.comp (LinearMap.inl ℝ ℝ Plane))
  change LinearMap.det T.toLinearMap = LinearMap.det U.toLinearMap
  have he : LinearMap.toMatrix (e.prod f) (e.prod f) T.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix e e LinearMap.id) 0
        (LinearMap.toMatrix e f A) (LinearMap.toMatrix f f U.toLinearMap) := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix,A,h,hu,Finsupp.single_apply]
  rw [← LinearMap.det_toMatrix (e.prod f),he,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_id,one_mul,LinearMap.det_toMatrix]

theorem axis_det {η X m ρ : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (B : PhysicalC3Data η b X m ρ) (i : OpenMasks b) {s : ℝ} {x : Plane}
    (hz : (0,s,x) ∈ slab B.D) :
    (base (B.cone.P i (0,s,x)) 0).det =
      (transverseD (idealPair b (openChoice i)) (η,s,x)).det := by
  obtain ⟨_,h₀,_,h₁⟩ := B.guardData.rate i _ hz
  have he₀ := h₀
  have he₁ := h₁
  rw [idealRate_eq B.guardData.eta_pos B.guardData.axis_basis] at he₀
  rw [orthoStep_zero B.guardData.eta_pos B.guardData.axis_basis,
    idealRate_eq B.guardData.eta_pos B.guardData.axis_basis] at he₁
  rw [B.hDeriv,←actual_ideal_transverse_eq B.guardData.eta_pos B.guardData.axis_basis
    (openChoice i) s x he₀ he₁]
  apply base_triangular_det
  · intro v
    change (fderiv ℝ (orthoPair η b (openChoice i)) (0,s,x) (0,v)).2.1 = _
    rw [physical_pair_derivative h₀.ne' h₁.ne']
    simp
  · intro v
    change (fderiv ℝ (orthoPair η b (openChoice i)) (0,s,x) (0,0,v)).2.2 = _
    rw [physical_pair_derivative h₀.ne' h₁.ne']
    rfl

theorem plane_scale_det (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ Plane).det = c^2 := by
  change LinearMap.det (c • (LinearMap.id : Plane →ₗ[ℝ] Plane)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [Plane,Module.finrank_prod]

#print axioms base_triangular_det
#print axioms axis_det
#print axioms plane_scale_det

end MAIS.CoinLine.ParityChart
