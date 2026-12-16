import ParityChartPrimeData

/-! The real integer basis and its residue basis are kept distinct.
The exact axis uses g_F, whereas the small integer ePrime may be used
after reduction. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def intCross (u v : IVec) : IVec :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def primeCross (u v : PVec) : PVec :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def eActual : IVec := intCross vInteger (dgForce Length827Bridge.full)

theorem primeCross_cast (u v : IVec) :
    primeCross (intToPrime u) (intToPrime v)=intToPrime (intCross u v) := by
  simp only [primeCross,intCross,intToPrime,Int.cast_sub,Int.cast_mul]

theorem primeCross_smul_right (c : PR) (u v : PVec) :
    primeCross u (c • v)=c • primeCross u v := by
  simp only [primeCross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem primeDot_smul_right (c : PR) (u v : PVec) :
    primeDot u (c • v)=c*primeDot u v := by
  simp only [primeDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem primeDot_smul_left (c : PR) (u v : PVec) :
    primeDot (c • u) v=c*primeDot u v := by
  simp only [primeDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem primeCross_vT : primeCross vPrime TPrime=ePrime := by
  let t : IVec := (1,713,827)
  have hT : intToPrime t=TPrime := by simp only [t,intToPrime,TPrime,Int.cast_one,Int.cast_ofNat]
  have hE : intCross vInteger t=eInteger := by decide +kernel
  rw [←cast_vInteger,←hT,primeCross_cast,hE,cast_eInteger]

theorem reduce_eActual : intToPrime eActual=(895:PR) • ePrime := by
  rw [eActual,←primeCross_cast,cast_vInteger,common_prime_gradient,gPrime,
    primeCross_smul_right,primeCross_vT]

theorem eActual_orthogonal : intDot vInteger eActual=0 ∧
    intDot (dgForce Length827Bridge.full) eActual=0 := by
  constructor <;> simp only [eActual,intDot,intCross] <;> ring

theorem dg_integer_perp (m : Choice) : intDot vInteger (dgForce m)=0 := by
  have h := orthogonal_force m 1 0
  change dot V (baseForce m) / size V = 0 at h
  have hv : size V ≠ 0 := by norm_num [V_size]
  have hz := (div_eq_zero_iff.mp h).resolve_right hv
  have hForce := congrArg (dot V) (dg_force_coordinates m)
  change dot V (_ • baseForce m)=dot V (intToHidden (dgForce m)) at hForce
  have hScale (a : ℝ) : dot V (a • baseForce m)=a*dot V (baseForce m) := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hScale,hz,mul_zero] at hForce
  apply Int.cast_injective (α:=ℝ)
  push_cast [intDot,vInteger]
  norm_num [dot,V,intToHidden] at hForce ⊢
  linear_combination -9924*hForce

theorem prime895_ne_zero : (895:PR)≠0 := by
  change ((895:ℤ):PR) ≠ 0
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide +kernel

theorem eActual_prime_norm : (intDot eActual eActual:PR)≠0 := by
  rw [←primeDot_cast,reduce_eActual,primeDot_smul_left,primeDot_smul_right]
  exact mul_ne_zero prime895_ne_zero (mul_ne_zero prime895_ne_zero e_prime_norm)

theorem gFull_prime_norm :
    (intDot (dgForce Length827Bridge.full) (dgForce Length827Bridge.full) : PR)≠0 := by
  rw [←primeDot_cast,common_prime_gradient]
  exact g_prime_norm

theorem real_axes_tied_prime {i : Site} (hi : H i=0) :
    primeDot (sitePrime i) (intToPrime (dgForce Length827Bridge.full))≠0 ∧
      primeDot (sitePrime i) (intToPrime eActual)≠0 := by
  obtain ⟨h₁,h₂⟩ := tied_prime_values hi
  rw [common_prime_gradient,reduce_eActual,primeDot_smul_right]
  exact ⟨h₁,mul_ne_zero prime895_ne_zero h₂⟩

#print axioms reduce_eActual
#print axioms dg_integer_perp
#print axioms eActual_prime_norm
#print axioms real_axes_tied_prime


end MAIS.CoinLine.ParityChart
