import ParityChartC1Force
import ParityChartC1Coord

/-! # Exact readout coefficient and the C.1 transverse quotient. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def rayGate (η s : ℝ) (i : Site) := g (terminal η s) i
def transverseGate (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (z : Plane) (i : Site) :=
  sideScale η * g (planeH b z) i

theorem signedRow_gate (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (σ : ℝ)
    (z : Box) (i : Site) :
    g (signedRow η b σ z).2 i = rayGate η z.2.1 i + z.1 * transverseGate η b z.2.2 i := by
  simp only [signedRow, rayGate, transverseGate,g,gate,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem signedRow_base {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {σ : ℝ}
    {z : Box} (hη : 0 < η) (hs : 0 < z.2.1) (m : Choice) :
    baseSum m (fun i => g (signedRow η b σ z).2 i) =
      (sideScale η*z.1) * baseSum m (fun i => g (planeH b z.2.2) i) := by
  have h0 : baseSum m (rayGate η z.2.1) = 0 := centered m (div_pos hs (Real.sqrt_pos.mpr hη))
  unfold baseSum at h0 ⊢
  rw [←zero_add (_ * _),←h0,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [signedRow_gate,transverseGate]
  ring

theorem nonlinear_terminal {η s σ : ℝ} (hη : 0 < η) (hs : 0 < s) (m : Choice) :
    η*nonlinear m σ 0 (terminal η s)-1 = qRay s := by
  have he : terminal η s = (√η)⁻¹ • ray s := by
    rw [terminal,ray,ray,smul_smul]
    congr 1
    ring
  have hg (i : Site) : g (terminal η s) i = (√η)⁻¹*g (ray s) i := by
    rw [he]; exact scaled_gate _ _ _
  have h1 := multiplier_center m σ hs (0:MAIS.CoinLine.Parity.Plane.W)
  rw [multiplier,show Original.axis 0 0 s (0:MAIS.CoinLine.Parity.Plane.W)=ray s by simp [Original.axis],
    mul_zero,zero_mul,sub_zero] at h1
  rw [←h1,nonlinear,nonlinear,mul_sum]
  apply congrArg (· - 1)
  apply sum_congr rfl
  intro i _
  rw [hg]
  simp only [mul_zero,zero_mul,bend_at_zero]
  field_simp [Real.sqrt_ne_zero'.mpr hη] <;> rw [Real.sq_sqrt hη.le] <;> ring

def amplifiedLogit (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (σ : ℝ)
    (z : Box) (i : Site) :=
  label i*σ*(rayGate η z.2.1 i+z.1*transverseGate η b z.2.2 i)

def rateError (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (σ : ℝ) (z : Box) :=
  η*∑ i ∈ pattern m, weight eps i *
    (transverseGate η b z.2.2 i *
      (2*rayGate η z.2.1 i+z.1*transverseGate η b z.2.2 i)/4+
     (rayGate η z.2.1 i+z.1*transverseGate η b z.2.2 i)^2*
       amplifiedLogit η b σ z i*bendJet (z.1*amplifiedLogit η b σ z i))

theorem nonlinear_rate {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {σ : ℝ} {z : Box} (hη : 0 < η) (hs : 0 < z.2.1) (m : Choice) :
    η*nonlinear m σ z.1 (signedRow η b σ z).2-1 = qRay z.2.1+z.1*rateError η b m σ z := by
  rw [←nonlinear_terminal (σ:=σ) hη hs m]
  have hh : (η*nonlinear m σ z.1 (signedRow η b σ z).2) =
      η*nonlinear m σ 0 (terminal η z.2.1)+z.1*rateError η b m σ z := by
    unfold nonlinear rateError
    simp only [mul_zero,zero_mul,bend_at_zero]
    rw [mul_left_comm z.1 η,←mul_add]
    apply congrArg (η*·)
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [signedRow_gate,show label i*(σ*z.1*(rayGate η z.2.1 i+
      z.1*transverseGate η b z.2.2 i)) = z.1*amplifiedLogit η b σ z i by
      unfold amplifiedLogit;ring]
    rw [show bend (z.1*amplifiedLogit η b σ z i)= 1/4+
      (z.1*amplifiedLogit η b σ z i)*bendJet (z.1*amplifiedLogit η b σ z i) by
      rw [bendJet_eq];ring]
    change _ = weight eps i*(rayGate η z.2.1 i)^2*(1/4)+_
    ring
  linarith

def rate (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (σ : ℝ) (z : Box) :=
  qRay z.2.1 - σ*η*sideScale η*baseSum m (fun i => g (planeH b z.2.2) i) +
    z.1*rateError η b m σ z

theorem frozen_readout {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {σ : ℝ}
    {z : Box} (hη : 0 < η) (hs : 0 < z.2.1) (hσ : σ^2 = 1) (m : Choice) :
    (frozenRow η (pattern m) (signedRow η b σ z)).1 =
      (-σ)*(z.1*rate η b m σ z) := by
  rw [show signedRow η b σ z = (σ*z.1,(signedRow η b σ z).2) from rfl,
    frozenRow_components]
  dsimp only
  rw [signedRow_base (σ:=σ) hη hs m]
  have h := nonlinear_rate (b:=b) (σ:=σ) hη hs m
  unfold rate
  linear_combination -σ*z.1*h -
    (z.1*η*sideScale η*baseSum m (fun i => g (planeH b z.2.2) i))*hσ
    
#print axioms frozen_readout


end MAIS.CoinLine.ParityChart
