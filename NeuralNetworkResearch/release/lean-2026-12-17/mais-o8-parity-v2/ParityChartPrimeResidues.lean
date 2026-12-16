import ParityChartPrimeModCore

/-! Constant arithmetic in the prime field. Numeric modular tests are
performed on integer representatives, avoiding expansion of real sums. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem prime_coefficient : -(Length827Grid.A:PR)*(227:PR)=895 := by
  have ha : Length827Grid.A = -762055129 := Length827Grid.totals .balance
  rw [ha]
  change -(↑(-762055129:ℤ):PR)*(↑(227:ℤ):PR)=(↑(895:ℤ):PR)
  rw [←Int.cast_neg,←Int.cast_mul,ZMod.intCast_eq_intCast_iff' _ _ 1361]
  decide +kernel

theorem common_prime_gradient (m : Choice) : intToPrime (dgForce m)=gPrime := by
  change ((dgCoord m .count:PR),(dgCoord m .price:PR),(dgCoord m .coin:PR)) =
    ((895:PR)*1,(895:PR)*713,(895:PR)*827)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (dgCoord m .count:PR)=(895:PR)*1
    rw [dg_prime_coord,show Length827Grid.top .count=227 by rfl]
    simp only [Int.cast_ofNat,prime_coefficient,mul_one]
  · change (dgCoord m .price:PR)=(895:PR)*713
    rw [dg_prime_coord,show Length827Grid.top .price=227*713 by rfl,Int.cast_mul,←mul_assoc]
    simp only [Int.cast_ofNat,prime_coefficient]
  · change (dgCoord m .coin:PR)=(895:PR)*827
    rw [dg_prime_coord,show Length827Grid.top .coin=227*827 by rfl,Int.cast_mul,←mul_assoc]
    simp only [Int.cast_ofNat,prime_coefficient]

def intDot (u v : IVec) : ℤ := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def vInteger : IVec := (-3060,12,-5)
def eInteger : IVec := (13489,2530615,-2181792)
def gInteger : IVec := (895,895*713,895*827)

theorem primeDot_cast (u v : IVec) :
    primeDot (intToPrime u) (intToPrime v)=(intDot u v:PR) := by
  simp only [primeDot,intToPrime,intDot,Int.cast_add,Int.cast_mul]

theorem cast_vInteger : intToPrime vInteger=vPrime := by
  simp only [intToPrime,vInteger,vPrime,Int.cast_neg,Int.cast_ofNat]
theorem cast_eInteger : intToPrime eInteger=ePrime := by
  simp only [intToPrime,eInteger,ePrime,Int.cast_neg,Int.cast_ofNat]
theorem cast_gInteger : intToPrime gInteger=gPrime := by
  simp only [intToPrime,gInteger,gPrime,TPrime,Int.cast_mul,Int.cast_ofNat,Prod.smul_mk,smul_eq_mul,mul_one]

theorem v_prime_norm : primeDot vPrime vPrime ≠ 0 := by
  rw [←cast_vInteger,primeDot_cast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide +kernel
theorem e_prime_norm : primeDot ePrime ePrime ≠ 0 := by
  rw [←cast_eInteger,primeDot_cast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide +kernel
theorem g_prime_norm : primeDot gPrime gPrime ≠ 0 := by
  rw [←cast_gInteger,primeDot_cast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide +kernel
theorem prime_perpendicular : primeDot vPrime gPrime=0 ∧ primeDot vPrime ePrime=0 ∧
    primeDot gPrime ePrime=0 := by
  rw [←cast_vInteger,←cast_gInteger,←cast_eInteger,primeDot_cast,primeDot_cast,primeDot_cast]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide +kernel

#print axioms common_prime_gradient
#print axioms prime_perpendicular


end MAIS.CoinLine.ParityChart
