import HigherContinuity
namespace MF01.General
open Polynomial
noncomputable section

/-- S₂ consists precisely of the constant and X, X², X⁴ slots. -/
theorem space2_coeff_zero {u d:ℕ→ℕ→ℝ} {Pq:P} (h:Pq∈canonicalSpace u d 2)
    {r:ℕ} (h0:r≠0) (h1:r≠1) (h2:r≠2) (h4:r≠4) : Pq.coeff r=0 := by
  obtain ⟨c,a,rfl⟩ := h
  rw [Fin.sum_univ_three]
  simp [canonicalFlag,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X,h0,h1,h2,h4]

def lowA (u:ℕ→ℕ→ℝ) : ℝ := 2*u 3 1
def lowB (u:ℕ→ℕ→ℝ) : ℝ := 2*u 3 0
def lowS (d:ℕ→ℕ→ℝ) : ℝ := d 3 1
def lowT (d:ℕ→ℕ→ℝ) : ℝ := d 3 0

theorem gate3_U (u d:ℕ→ℕ→ℝ) :
    gateU u d 0 = C (lowA u/2)*X^2+C (lowB u/2)*X := by
  unfold gateU lowA lowB
  rw [Fin.sum_univ_two]
  simp [canonicalFlag,add_comm]

theorem gate3_D (u d:ℕ→ℕ→ℝ) :
    gateD u d 0 = C (lowS d)*X^2+C (lowT d)*X := by
  unfold gateD lowS lowT
  rw [Fin.sum_univ_two]
  simp [canonicalFlag,add_comm]

set_option maxHeartbeats 1000000 in
/-- Original §4 F₃ coefficient formulas after the actual global
output-only descent. The X⁷ coefficient vanishes as in the manuscript. -/
theorem gate3_coefficients (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:3≤m) :
    let F3 := recoverAt m F 3
    F3.coeff 7=0 ∧ F3.coeff 6=lowA u ∧ F3.coeff 5=lowB u ∧
      F3.coeff 3=lowA u*lowB u/2-2*lowS d*lowT d := by
  dsimp only
  let F3 := recoverAt m F 3
  let W := (canonicalFlag u d 2+gateU u d 0)^2-gateD u d 0^2
  have htop := recovered_topPlus u d m F hf 3 (by decide) hm
  have hW := canonicalFlag_difference u d 0
  have hL : F3-W∈canonicalSpace u d 2 := by
    have he : F3-W=(F3-canonicalFlag u d 3)-(W-canonicalFlag u d 3) := by ring
    rw [he]
    exact canonicalSpace_sub htop hW
  have hcoeff (r:ℕ) (h0:r≠0) (h1:r≠1) (h2:r≠2) (h4:r≠4) :
      F3.coeff r=W.coeff r := sub_eq_zero.mp (by rw [← coeff_sub]; exact space2_coeff_zero hL h0 h1 h2 h4)
  let A := lowA u
  let B := lowB u
  let s := lowS d
  let t := lowT d
  have hpoly : W = X^8+C (2*u 3 1)*X^6+C (2*u 3 0)*X^5+C ((u 3 1)^2-s^2)*X^4+
      C (2*(u 3 1)*(u 3 0)-2*s*t)*X^3+C ((u 3 0)^2-t^2)*X^2 := by
    have hU : gateU u d 0=C (u 3 1)*X^2+C (u 3 0)*X := by
      unfold gateU
      rw [Fin.sum_univ_two]
      simp [canonicalFlag,add_comm]
    have hV : canonicalFlag u d 2=X^4 := by rw [canonicalFlag]
    change (canonicalFlag u d 2+gateU u d 0)^2-gateD u d 0^2=_
    rw [hV,hU,gate3_D]
    simp only [map_sub,map_mul,map_pow,C_ofNat]
    ring
  change F3.coeff 7=0 ∧ F3.coeff 6=A ∧ F3.coeff 5=B ∧ F3.coeff 3=A*B/2-2*s*t
  rw [hcoeff 7 (by decide) (by decide) (by decide) (by decide),
      hcoeff 6 (by decide) (by decide) (by decide) (by decide),
      hcoeff 5 (by decide) (by decide) (by decide) (by decide),
      hcoeff 3 (by decide) (by decide) (by decide) (by decide),hpoly]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,ite_true,mul_one]
  norm_num [A,B,lowA,lowB]
  ring

theorem gate3_alpha (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:3≤m) :
    let F3:=recoverAt m F 3
    F3.coeff 3-F3.coeff 6*F3.coeff 5/2=-2*lowS d*lowT d := by
  obtain ⟨_,h6,h5,h3⟩ := gate3_coefficients u d m F hf hm
  dsimp only
  rw [h6,h5,h3]
  ring

#print axioms gate3_coefficients
#print axioms gate3_alpha
end
end MF01.General
