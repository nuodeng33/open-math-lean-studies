import FirstPeakOcticPairedBlowup
import FirstPeakOcticSampling

/-! A common zero at zero and at an integral nonzero scale permits division before interpolation. No estimate on the inverse of the scale enters. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

open Polynomial
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

omit [CharZero K] in
theorem transverse (unit : ∀ n : ℕ, n≠0 → v (n:K)=1) (z : K) (nz : z≠0) (hz : v z≤1)
    (p q : K[X]) (cp : p.eval 0=0) (zp : p.eval z=0)
    (b : ∀ n : K, v n=1 → v (p.eval n-n*q.eval n)<1) : v (q.eval z)<1 := by
  have d : X-C (0:K) ∣ p := dvd_iff_isRoot.mpr cp
  rw [map_zero,sub_zero] at d
  obtain ⟨r,e⟩ := d
  rw [e,eval_mul,eval_X] at zp
  have zr := (mul_eq_zero.mp zp).resolve_left nz
  have k : v ((r-q).eval z)<1 := by
    apply sampling v unit z hz
    intro j pos
    have h := b _ (unit j pos)
    rw [e,eval_mul,eval_X,←mul_sub,map_mul,unit j pos,one_mul] at h
    rw [eval_sub]
    exact h
  rw [eval_sub,zr,zero_sub,v.map_neg] at k
  exact k

omit [CharZero K] in
theorem transport_estimate (x y : Fin 11 → K) (q : Point K) (w : Velocity K)
    (z : K) (hz : v z=1) (d : v w.d≤1)
    (h0 : ∀ k, v (x k-raw (slide q w z 0) k)<1)
    (h1 : ∀ k, v (y k-raw (slide q w z 1) k)<1) (i : Fin 6) :
    v ((y (lower i)-x (lower i)+z*w.d*x (lower i)+pairedRow x i)-
      (raw (slide q w z 1) (lower i)-raw (slide q w z 0) (lower i)+
        z*w.d*raw (slide q w z 0) (lower i)+pairedRow (raw (slide q w z 0)) i))<1 := by
  have v1 := v.map_sub_lt (h1 (lower i)) (h0 (lower i))
  have v2 : v (z*w.d*(x (lower i)-raw (slide q w z 0) (lower i)))<1 := by
    rw [map_mul,map_mul,hz,one_mul]
    exact (mul_le_of_le_one_left zero_le d).trans_lt (h0 (lower i))
  have v3 : v (pairedRow x i-pairedRow (raw (slide q w z 0)) i)<1 := by
    unfold pairedRow
    split
    · exact h0 (upper i)
    rw [sub_self,map_zero]
    exact zero_lt_one
  convert v.map_add_lt (v.map_add_lt v1 v2) v3 using 2
  ring

#print axioms transverse
#print axioms transport_estimate
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
