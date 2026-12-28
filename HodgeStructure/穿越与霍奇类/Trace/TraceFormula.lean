import TraceWindow
import TraceCoeff

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

variable {K : Type*} [Field K] {N M : Matrix ι ι K} {D q : ℕ}

theorem double_cancel [Module.IsTorsionFree ℤ T] {x y : T} (h : x+x=y+y) : x = y := by
  by_contra hn
  apply smul_ne_zero (show (2:ℤ) ≠ 0 by decide) (sub_ne_zero.mpr hn)
  rw [smul_sub,two_smul ℤ,two_smul ℤ,h,sub_self]

/-- Equality in the boundary ring for *every* numerator with the stated
denominator. Higher coefficients of B do not enter. -/
theorem Data.boundary (J : Data N M D q) (hq : 0 < q) (hd : 0 < D)
    (hn : N*N = 0) {c : J.R}
    (hc : J.loc c = (J.loc J.u)^((2*q-1)*D) * trace (J.loc.mapMatrix J.B * J.P)) :
    J.bd c = (scalar q).leadingCoeff • (J.t^q * J.base (trace ((N*M)^q))) := by
  have hu : J.bd (J.u^D) = 0 := by rw [map_pow,J.van,zero_pow hd.ne']
  have h : c+c = num q (J.u^D) J.rank J.B := by
    apply J.inj
    rw [map_add,hc,J.numerator hq,mul_add]
  apply double_cancel
  rw [← map_add,h,numerator_value hq J.rank J.bd J.base hu hn J.stop J.start,
    map_add,mul_add,smul_add]

/-- Formula for the top coefficient after multiplying by the order,
with the trace on the image-sized matrix. -/
theorem Data.formula (J : Data N M D (q+1)) (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D) {c : J.R}
    (hc : J.loc c = (J.loc J.u)^((2*(q+1)-1)*D) * trace (J.loc.mapMatrix J.B * J.P)) :
    ((q:ℤ)+1) • J.bd c = ((-1:ℤ)^q * (Nat.choose (2*q) q : ℤ)) •
      (J.t^(q+1) * J.base (trace ((V*M*U)^(q+1)))) := by
  have eq : trace ((N*M)^(q+1)) = trace ((V*M*U)^(q+1)) := by
    rw [hN,Matrix.mul_assoc,rectangular_trace U (V*M) (Nat.succ_pos _)]
  rw [J.boundary (Nat.succ_pos _) hd hn hc,eq,smul_smul,binomial_law]

end TraceCost
end
