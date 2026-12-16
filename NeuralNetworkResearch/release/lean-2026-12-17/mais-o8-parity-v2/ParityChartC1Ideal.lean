import ParityChartC1Step

/-! # Identification of the actual zero-amplitude half step with (B.1). -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

theorem hidden_dot (X U : Hidden3) : ⟪hiddenE X,hiddenE U⟫ = dot X U := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]
  change ∑ i : Fin 3, (fun j => hiddenE X j) i * (fun j => hiddenE U j) i = _
  rw [hiddenE_apply,hiddenE_apply]
  simp [Fin.sum_univ_succ,dot]
  ring

theorem baseForce_inner (m : Choice) (U : Hidden3) :
    ⟪hiddenE (baseForce m),hiddenE U⟫ = baseSum m (fun i => g U i) := by
  rw [real_inner_comm,hidden_dot,baseForce,original_force,dot]
  simp only [baseSum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold g gate x
  ring

def fixedGradient (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) : Plane :=
  (2*(L:ℝ)^2/eps) • planeOf b (baseForce m)

theorem gradient_fixed {η : ℝ} (hη : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) :
    chartGradient η b m = fixedGradient b m := by
  unfold chartGradient fixedGradient
  congr 1
  have he : eps ≠ 0 := by norm_num [eps]
  have hl : (L:ℝ) ≠ 0 := by norm_num [L]
  unfold sideScale
  field_simp [hη.ne', he,hl] <;> ring

theorem fixedGradient_original {η : ℝ} (hη : 0 < η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis) (m : Choice) :
    planeE b (fixedGradient b m) = (2*(L:ℝ)^2/eps) • hiddenE (baseForce m) := by
  have h := baseForce_in_plane hη hb m
  calc
    _ = hiddenE (planeH b (fixedGradient b m)) := by simp [planeH]
    _ = _ := by rw [fixedGradient,planeH_smul,hiddenE_smul,←h]

def idealRate (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (σ s : ℝ) (z : Plane) :=
  qRay s-σ*(sideScale η)^2*⟪planeE b (fixedGradient b m),planeE b z⟫

theorem idealRate_eq {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (m : Choice) (σ s : ℝ) (z : Plane) :
    rate η b m σ (0,s,z) = idealRate η b m σ s z := by
  have he : eps ≠ 0 := by norm_num [eps]
  have hl : (L:ℝ) ≠ 0 := by norm_num [L]
  rw [idealRate,fixedGradient_original hη hb,real_inner_smul_left,
    show planeE b z = hiddenE (planeH b z) by simp [planeH],baseForce_inner,
    rate]
  dsimp only
  unfold sideScale
  field_simp [he,hl] <;> ring

def idealStep (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (σ s : ℝ) (z : Plane) : Plane :=
  (idealRate η b m σ s z)⁻¹ • (z+σ • fixedGradient b m)

theorem orthoStep_zero {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (m : Choice) (σ s : ℝ) (z : Plane) :
    orthoStep η b m σ (0,s,z) = (0,s,idealStep η b m σ s z) := by
  simp [orthoStep,idealStep,idealRate_eq hη hb,gradient_fixed hη]

theorem ideal_readout_unnormalized (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) {σ : ℝ} (hσ : σ^2=1) (s : ℝ) (z : Plane) :
    (-σ)*idealRate η b m σ s z =
      (-qRay s)*σ+(sideScale η)^2*⟪planeE b (fixedGradient b m),planeE b z⟫ := by
  unfold idealRate
  linear_combination (sideScale η)^2*⟪planeE b (fixedGradient b m),planeE b z⟫*hσ

#print axioms idealRate_eq
#print axioms orthoStep_zero
#print axioms ideal_readout_unnormalized


end MAIS.CoinLine.ParityChart
