import ParityChartC3OpenMasks
import Mathlib.Algebra.Field.ZMod

/-! Original Appendix B.1–B.2 integer normalization. No mask is assumed
fixed and no chart coefficient is rounded. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

abbrev IVec := ℤ × ℤ × ℤ
abbrev PR := ZMod 1361
instance prime1361Fact : Fact (Nat.Prime 1361) := ⟨by norm_num⟩
abbrev PVec := PR × PR × PR

def dgCoord (m : Choice) (f : Length827Grid.Field) : ℤ :=
  Length827Grid.weighted f-Length827Grid.D*Length827Bridge.skipped f m 68

def dgForce (m : Choice) : IVec := (dgCoord m .count,dgCoord m .price,dgCoord m .coin)
def intToHidden (U : IVec) : Hidden3 := ((U.1:ℝ),(U.2.1:ℝ),(U.2.2:ℝ))
def intToPrime (U : IVec) : PVec := ((U.1:PR),(U.2.1:PR),(U.2.2:PR))
def vPrime : PVec := (-3060,12,-5)
def TPrime : PVec := (1,713,827)
def gPrime : PVec := (895:PR) • TPrime
def ePrime : PVec := (13489,2530615,-2181792)
def primeDot (U T : PVec) : PR := U.1*T.1+U.2.1*T.2.1+U.2.2*T.2.2
def sitePrime (i : Site) : PVec := (1,(p i:PR),(c i:PR))

theorem dg_halfSum (m : Choice) (f : Length827Grid.Field) (u : Site → ℝ)
    (he : ∀ i : Site, (Length827Grid.term f (c i) (labelZ i) (p i) : ℝ)=label i*u i) :
    (2*(L:ℝ)^2/eps*(Length827Grid.D:ℝ))*baseSum m u=(dgCoord m f:ℝ) := by
  have hh := halfsum m f u he
  push_cast [dgCoord]
  norm_num [L,Length827Grid.D,eps] at hh ⊢
  linarith only [hh]

theorem dg_force_coordinates (m : Choice) :
    (2*(L:ℝ)^2/eps*(Length827Grid.D:ℝ)) • baseForce m=intToHidden (dgForce m) := by
  rw [baseForce,original_force]
  apply Prod.ext <;> try (apply Prod.ext)
  · simp only [intToHidden,dgForce,Prod.smul_fst,smul_eq_mul]
    exact dg_halfSum m .count (fun _ => 1) (fun i => by simp only [Length827Grid.term,label_eq,mul_one])
  · simp only [intToHidden,dgForce,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact dg_halfSum m .price (fun i => (p i:ℝ)) (fun i => by simp only [Length827Grid.term,Int.cast_mul,label_eq,Int.cast_natCast])
  · simp only [intToHidden,dgForce,Prod.smul_snd,smul_eq_mul]
    exact dg_halfSum m .coin (fun i => (c i:ℝ)) (fun i => by simp only [Length827Grid.term,Int.cast_mul,label_eq,Int.cast_natCast])

theorem physical_int_gradient {η : ℝ} (hη : 0<η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis) (m : Choice) :
    (Length827Grid.D:ℝ) • planeH b (fixedGradient b m)=intToHidden (dgForce m) := by
  apply hiddenE.injective
  rw [hiddenE_smul,show hiddenE (planeH b (fixedGradient b m)) =
    planeE b (fixedGradient b m) by simp [planeH],fixedGradient_original hη hb,smul_smul,
    ←dg_force_coordinates,hiddenE_smul,mul_comm (Length827Grid.D:ℝ)]


#print axioms physical_int_gradient


end MAIS.CoinLine.ParityChart
