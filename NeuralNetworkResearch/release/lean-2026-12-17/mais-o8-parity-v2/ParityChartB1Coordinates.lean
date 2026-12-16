import ParityChartPrimeActualAxes
import ParityValVec

/-! True integer-axis coordinates of the real Appendix B.2 plane. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def gActual : IVec := dgForce Length827Bridge.full
def intG : ℤ := intDot gActual gActual
def intE : ℤ := intDot eActual eActual
def intP (m : Choice) : ℤ := intDot (dgForce m) gActual
def intQ (m : Choice) : ℤ := intDot (dgForce m) eActual

def gHidden : Hidden3 := intToHidden gActual
def eHidden : Hidden3 := intToHidden eActual
def vHidden : Hidden3 := intToHidden vInteger
def hiddenD : ℝ := Length827Grid.D
def coordB (x : Hidden3) := dot gHidden x
def coordC (x : Hidden3) := dot eHidden x
def actualCoord (b : OrthonormalBasis (Fin 3) ℝ E3) (a : ℝ) (x : Plane) : Val.Vec ℝ :=
  (a,coordB (hiddenD • planeH b x),coordC (hiddenD • planeH b x))

theorem dot_intToHidden (x y : IVec) : dot (intToHidden x) (intToHidden y) = (intDot x y:ℝ) := by
  simp only [dot,intToHidden,intDot,Int.cast_add,Int.cast_mul]
theorem dot_addR (x y z : Hidden3) : dot x (y+z)=dot x y+dot x z := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring
theorem dot_smulR (x y : Hidden3) (r : ℝ) : dot x (r • y)=r*dot x y := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
theorem dot_commR (x y : Hidden3) : dot x y=dot y x := by unfold dot;ring
theorem dot_smulL (x y : Hidden3) (r : ℝ) : dot (r • x) y=r*dot x y := by
  rw [dot_commR,dot_smulR,dot_commR y]

theorem intG_ne : (intG:ℝ)≠0 := by
  have hi : intG≠0 := by
    intro h
    exact gFull_prime_norm (by change (intG:PR)=0; rw [h,Int.cast_zero])
  exact_mod_cast hi
theorem intE_ne : (intE:ℝ)≠0 := by
  have hi : intE≠0 := by
    intro h
    exact eActual_prime_norm (by change (intE:PR)=0; rw [h,Int.cast_zero])
  exact_mod_cast hi
theorem hiddenD_ne : hiddenD≠0 := by norm_num [hiddenD,Length827Grid.D]

def hiddenCross (u v : Hidden3) : Hidden3 :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)

theorem cross_hidden_cast (u v : IVec) :
    hiddenCross (intToHidden u) (intToHidden v)=intToHidden (intCross u v) := by
  simp only [hiddenCross,intCross,intToHidden,Int.cast_sub,Int.cast_mul]

theorem eHidden_cross : eHidden=hiddenCross vHidden gHidden := by
  rw [eHidden,vHidden,gHidden,cross_hidden_cast,eActual,gActual]

theorem v_dot_g (m : Choice) : dot vHidden (intToHidden (dgForce m))=0 := by
  rw [vHidden,dot_intToHidden,dg_integer_perp,Int.cast_zero]

theorem v_perp_planeH {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    (x : Plane) : dot vHidden (planeH b x)=0 := by
  have hv : vHidden=(12*(L:ℝ)) • V := by
    norm_num [vHidden,vInteger,intToHidden,L,V,Prod.smul_mk]
  have ha : axis=‖axis‖ • b 0 := by
    rw [hb,unitAxis,smul_smul,mul_inv_cancel₀ axis_norm_pos.ne',one_smul]
  rw [hv,dot_smulL,←hidden_dot,show hiddenE V=axis by rfl,
    show hiddenE (planeH b x)=planeE b x by simp [planeH],ha,planeE,real_inner_smul_left,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,
    b.orthonormal.inner_eq_zero (by decide : (0:Fin 3)≠1),
    b.orthonormal.inner_eq_zero (by decide : (0:Fin 3)≠2)]
  ring

theorem planeH_injective (b : OrthonormalBasis (Fin 3) ℝ E3) : Function.Injective (planeH b) := by
  intro x y h
  have he := congrArg hiddenE h
  simp only [planeH,MeasurableEquiv.apply_symm_apply] at he
  have hf (z : Plane) : ⟪b 1,planeE b z⟫=z.1 := by
    rw [planeE,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      b.orthonormal.inner_eq_zero (by decide : (1:Fin 3)≠2)]
    ring
  have hg (z : Plane) : ⟪b 2,planeE b z⟫=z.2 := by
    rw [planeE,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      b.orthonormal.inner_eq_zero (by decide : (2:Fin 3)≠1)]
    ring
  exact Prod.ext ((hf x).symm.trans ((congrArg (fun z => ⟪b 1,z⟫) he).trans (hf y)))
    ((hg x).symm.trans ((congrArg (fun z => ⟪b 2,z⟫) he).trans (hg y)))

theorem cross_norm_identity (v g : Hidden3) :
    dot (hiddenCross v g) (hiddenCross v g)=dot v v*dot g g-(dot v g)^2 := by
  simp only [dot,hiddenCross]
  ring

theorem gram_identity (v g x : Hidden3) :
    (dot v v*dot g g-(dot v g)^2) • x =
      (dot g g*dot v x-dot v g*dot g x) • v +
      (dot v v*dot g x-dot v g*dot v x) • g +
      dot (hiddenCross v g) x • hiddenCross v g := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [dot,hiddenCross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add] <;> ring

theorem coord_reconstruct {x : Hidden3} (hx : dot vHidden x=0) :
    x = (coordB x/(intG:ℝ)) • gHidden + (coordC x/(intE:ℝ)) • eHidden := by
  have hg : dot gHidden gHidden=(intG:ℝ) := dot_intToHidden _ _
  have hE : dot eHidden eHidden=(intE:ℝ) := dot_intToHidden _ _
  have hvG : dot vHidden gHidden=0 := v_dot_g _
  have hN : (intE:ℝ)=dot vHidden vHidden*(intG:ℝ) := by
    rw [←hE,eHidden_cross,cross_norm_identity,hvG,hg,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  have hh := gram_identity vHidden gHidden x
  rw [←eHidden_cross,hg,hvG,hx,zero_pow (by decide : (2:ℕ)≠0)] at hh
  simp only [zero_mul,mul_zero,sub_zero,zero_smul,zero_add,←hN] at hh
  change (intE:ℝ) • x = (dot vHidden vHidden*coordB x) • gHidden+coordC x • eHidden at hh
  apply smul_right_injective Hidden3 intE_ne
  change (intE:ℝ) • x=(intE:ℝ) • ((coordB x/(intG:ℝ)) • gHidden+(coordC x/(intE:ℝ)) • eHidden)
  rw [hh,smul_add,smul_smul,smul_smul]
  have hA : (intE:ℝ)*(coordB x/(intG:ℝ))=dot vHidden vHidden*coordB x := by
    rw [hN,mul_assoc,←mul_div_assoc,mul_comm (intG:ℝ),mul_div_cancel_right₀ _ intG_ne]
  have hB : (intE:ℝ)*(coordC x/(intE:ℝ))=coordC x := by rw [←mul_div_assoc,mul_comm (intE:ℝ),mul_div_cancel_right₀ _ intE_ne]
  rw [hA,hB]

theorem actualCoord_inj {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    (a : ℝ) : Function.Injective (actualCoord b a) := by
  intro x y h
  have hB : coordB (hiddenD • planeH b x)=coordB (hiddenD • planeH b y) :=
    congrArg (fun z : Val.Vec ℝ => z.2.1) h
  have hC : coordC (hiddenD • planeH b x)=coordC (hiddenD • planeH b y) :=
    congrArg (fun z : Val.Vec ℝ => z.2.2) h
  apply planeH_injective b
  apply smul_right_injective Hidden3 hiddenD_ne
  have hx : dot vHidden (hiddenD • planeH b x)=0 := by rw [dot_smulR,v_perp_planeH hb,mul_zero]
  have hy : dot vHidden (hiddenD • planeH b y)=0 := by rw [dot_smulR,v_perp_planeH hb,mul_zero]
  change hiddenD • planeH b x=hiddenD • planeH b y
  calc
    _ = _ := coord_reconstruct hx
    _ = _ := by rw [hB,hC]
    _ = _ := (coord_reconstruct hy).symm

#print axioms coord_reconstruct
#print axioms actualCoord_inj


end MAIS.CoinLine.ParityChart
