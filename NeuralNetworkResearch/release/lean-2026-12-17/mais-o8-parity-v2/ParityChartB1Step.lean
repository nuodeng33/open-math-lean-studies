import ParityChartB1Coordinates
import ParityChartC3Forward

/-! Real zero-amplitude half steps, transported exactly to the B.2 matrix.
The raw signed state uses a multiplier for each projective normalization. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def actualZ (s : ℝ) := -qRay s
def actualT (η : ℝ) := (sideScale η/hiddenD)^2

theorem dg_dot_coord (m : Choice) {y : Hidden3} (h : dot vHidden y=0) :
    dot (intToHidden (dgForce m)) y=
      (intP m:ℝ)*coordB y/(intG:ℝ)+(intQ m:ℝ)*coordC y/(intE:ℝ) := by
  calc
    _ = dot (intToHidden (dgForce m))
        ((coordB y/(intG:ℝ)) • gHidden + (coordC y/(intE:ℝ)) • eHidden) :=
      congrArg (dot (intToHidden (dgForce m))) (coord_reconstruct h)
    _ = _ := by
      rw [dot_addR,dot_smulR,dot_smulR,gHidden,eHidden,dot_intToHidden,dot_intToHidden]
      change (coordB y/(intG:ℝ))*(intP m:ℝ)+(coordC y/(intE:ℝ))*(intQ m:ℝ)=_
      simp only [div_eq_mul_inv]
      ring

theorem scaled_pairing_original {η : ℝ} (hη : 0<η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    (m : Choice) (x : Plane) :
    dot (intToHidden (dgForce m)) (hiddenD • planeH b x) =
      hiddenD^2*⟪planeE b (fixedGradient b m),planeE b x⟫ := by
  rw [←physical_int_gradient hη hb,dot_smulL,dot_smulR,←hidden_dot]
  simp only [hiddenD,planeH,MeasurableEquiv.apply_symm_apply]
  ring

theorem ideal_step_hidden {η : ℝ} (hη : 0<η) {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    (m : Choice) (σ s : ℝ) (x : Plane) (hR : idealRate η b m σ s x≠0) :
    idealRate η b m σ s x • (hiddenD • planeH b (idealStep η b m σ s x)) =
      hiddenD • planeH b x + σ • intToHidden (dgForce m) := by
  rw [idealStep,planeH_smul,smul_comm hiddenD _,smul_smul,mul_inv_cancel₀ hR,one_smul,
    planeH_add,smul_add,planeH_smul,smul_comm hiddenD σ]
  rw [show hiddenD • planeH b (fixedGradient b m)=_ from physical_int_gradient hη hb m]

theorem actual_half_step {η : ℝ} (hη : 0<η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    (m : Choice) {σ : ℝ} (hσ : σ^2=1) (s : ℝ) (x : Plane) (hR : idealRate η b m σ s x≠0) :
    Val.step (actualZ s) (actualT η) intG intE (intP m) (intQ m) (actualCoord b σ x)=
      idealRate η b m σ s x • actualCoord b (-σ) (idealStep η b m σ s x) := by
  have hh := ideal_step_hidden hη hb m σ s x hR
  have hv : dot vHidden (hiddenD • planeH b x)=0 := by rw [dot_smulR,v_perp_planeH hb,mul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change actualZ s*σ + actualT η*((intP m:ℝ)*coordB (hiddenD • planeH b x)/(intG:ℝ)+
        (intQ m:ℝ)*coordC (hiddenD • planeH b x)/(intE:ℝ)) = idealRate η b m σ s x*(-σ)
    rw [←dg_dot_coord m hv,scaled_pairing_original hη hb,actualZ,actualT,mul_comm _ (-σ),
      ideal_readout_unnormalized η b m hσ]
    field_simp [hiddenD_ne]
  · have hB := congrArg (dot gHidden) hh
    change dot gHidden (idealRate η b m σ s x • (hiddenD • planeH b (idealStep η b m σ s x))) =
      dot gHidden (hiddenD • planeH b x+σ • intToHidden (dgForce m)) at hB
    rw [dot_smulR,dot_addR,dot_smulR gHidden _ σ,dot_commR gHidden (intToHidden _),gHidden,dot_intToHidden] at hB
    change _ + (intP m:ℝ)*σ=_
    rw [mul_comm (intP m:ℝ)]
    exact hB.symm
  · have hC := congrArg (dot eHidden) hh
    change dot eHidden (idealRate η b m σ s x • (hiddenD • planeH b (idealStep η b m σ s x))) =
      dot eHidden (hiddenD • planeH b x+σ • intToHidden (dgForce m)) at hC
    rw [dot_smulR,dot_addR,dot_smulR eHidden _ σ,dot_commR eHidden (intToHidden _),eHidden,dot_intToHidden] at hC
    change _ + (intQ m:ℝ)*σ=_
    rw [mul_comm (intQ m:ℝ)]
    exact hC.symm

theorem val_step_smul (η s : ℝ) (m : Choice) (k : ℝ) (x : Val.Vec ℝ) :
    Val.step (actualZ s) (actualT η) intG intE (intP m) (intQ m) (k • x) =
      k • Val.step (actualZ s) (actualT η) intG intE (intP m) (intQ m) x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Val.step,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv] <;> ring

#print axioms actual_half_step
#print axioms val_step_smul


end MAIS.CoinLine.ParityChart
