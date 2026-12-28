import Mathlib.Tactic.IntervalCases
import Ch10Closure.PairGuardsExact
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
namespace Ch10Closure.PairGuardsExact
open Polynomial
noncomputable section
def d5Qactual : Polynomial ℝ := X^4+C (alphaD4 0 0 (-1) (-1) 1)*X^2+C (betaD4 0 0 (-1) (-1) 1)*X
def d5Qhat : Polynomial ℝ := 1+C (1/2:ℝ)*X^2+C (1/2:ℝ)*X^3
def d5Ghat : Polynomial ℝ := 1+X^4+C (2:ℝ)*X^5+X^6+X^7+X^9+X^10+X^11+X^12
theorem d5_Q_reciprocal : Polynomial.reflect 4 d5Qactual=d5Qhat := by
  ext i
  by_cases hi:i≤4
  · rw [coeff_reflect,revAt_le hi]
    interval_cases i <;> norm_num [d5Qactual,d5Qhat,alphaD4,betaD4,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  · rw [coeff_reflect,revAt_eq_self_of_lt (by omega)]
    have h0:i≠0:=by omega
    have h1:i≠1:=by omega
    have h2:i≠2:=by omega
    have h3:i≠3:=by omega
    have h4:i≠4:=by omega
    simp [d5Qactual,d5Qhat,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X,h0,h1,h2,h3,h4]
theorem d5_G_reciprocal : Polynomial.reflect 20 witnessG=d5Ghat := by
  have hg : witnessG=X^20+X^16+C (2:ℝ)*X^15+X^14+X^13+X^11+X^10+X^9+X^8 := by
    unfold witnessG witnessT witnessH witnessL
    rw [show (C (2:ℝ):ℝ[X])=2 from map_ofNat C 2];ring
  rw [hg]
  ext i
  by_cases hi:i≤20
  · rw [coeff_reflect,revAt_le hi]
    interval_cases i <;> norm_num [d5Ghat,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
  · rw [coeff_reflect,revAt_eq_self_of_lt (by omega)]
    have hn (j:Nat) (hj:j≤20):i≠j:=by omega
    simp [d5Ghat,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one,hn 0 (by decide),hn 4 (by decide),hn 5 (by decide),hn 6 (by decide),hn 7 (by decide),hn 8 (by decide),hn 9 (by decide),hn 10 (by decide),hn 11 (by decide),hn 12 (by decide),hn 13 (by decide),hn 14 (by decide),hn 15 (by decide),hn 16 (by decide),hn 20 (by decide)]
def d5S : Polynomial ℝ := 1+C (-1/4:ℝ)*X^2+C (-1/4:ℝ)*X^3+C (19/32:ℝ)*X^4+C (19/16:ℝ)*X^5+C (55/128:ℝ)*X^6+C (1/128:ℝ)*X^7+C (-1133/2048:ℝ)*X^8+C (-17/512:ℝ)*X^9
def d5R : Polynomial ℝ := 1+C (-3/4:ℝ)*X^2+C (-3/4:ℝ)*X^3+C (31/32:ℝ)*X^4+C (31/16:ℝ)*X^5
theorem d5Qhat_coeff (i:Nat) : d5Qhat.coeff i = (1:ℝ)*(if i=0 then 1 else 0) + (1/2:ℝ)*(if i=2 then 1 else 0) + (1/2:ℝ)*(if i=3 then 1 else 0) := by
  simp [d5Qhat,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
theorem d5Ghat_coeff (i:Nat) : d5Ghat.coeff i = (1:ℝ)*(if i=0 then 1 else 0) + (1:ℝ)*(if i=4 then 1 else 0) + (2:ℝ)*(if i=5 then 1 else 0) + (1:ℝ)*(if i=6 then 1 else 0) + (1:ℝ)*(if i=7 then 1 else 0) + (1:ℝ)*(if i=9 then 1 else 0) + (1:ℝ)*(if i=10 then 1 else 0) + (1:ℝ)*(if i=11 then 1 else 0) + (1:ℝ)*(if i=12 then 1 else 0) := by
  simp [d5Ghat,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
theorem d5S_coeff (i:Nat) : d5S.coeff i = (1:ℝ)*(if i=0 then 1 else 0) + (-1/4:ℝ)*(if i=2 then 1 else 0) + (-1/4:ℝ)*(if i=3 then 1 else 0) + (19/32:ℝ)*(if i=4 then 1 else 0) + (19/16:ℝ)*(if i=5 then 1 else 0) + (55/128:ℝ)*(if i=6 then 1 else 0) + (1/128:ℝ)*(if i=7 then 1 else 0) + (-1133/2048:ℝ)*(if i=8 then 1 else 0) + (-17/512:ℝ)*(if i=9 then 1 else 0) := by
  simp [d5S,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
theorem d5R_coeff (i:Nat) : d5R.coeff i = (1:ℝ)*(if i=0 then 1 else 0) + (-3/4:ℝ)*(if i=2 then 1 else 0) + (-3/4:ℝ)*(if i=3 then 1 else 0) + (31/32:ℝ)*(if i=4 then 1 else 0) + (31/16:ℝ)*(if i=5 then 1 else 0) := by
  simp [d5R,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
theorem d5_sqrt_certificate : X^10 ∣ d5Qhat*d5S^2-d5Ghat := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  simp only [pow_two,Polynomial.coeff_sub,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    d5Qhat_coeff,d5S_coeff,d5Ghat_coeff]
  interval_cases i <;> norm_num [Finset.sum_range_succ]
theorem d5_quotient_certificate : X^6 ∣ d5Qhat*d5R-d5S := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  simp only [Polynomial.coeff_sub,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    d5Qhat_coeff,d5R_coeff,d5S_coeff]
  interval_cases i <;> norm_num [Finset.sum_range_succ]
theorem prefix_cancel_right {p q:Polynomial ℝ} {N:Nat} (hq:q.coeff 0≠0) (h:X^N∣p*q) : X^N∣p := by
  by_cases hp:p=0
  · simp [hp]
  have hq':q≠0:=by intro hz;apply hq;simp [hz]
  have ht:=Polynomial.natTrailingDegree_mul hp hq'
  rw [Polynomial.natTrailingDegree_eq_zero.mpr (.inr hq),add_zero] at ht
  have hb:N≤p.natTrailingDegree:=by
    by_contra! hn
    have hh:(p*q).natTrailingDegree<N:=by rw [ht];exact hn
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero hp hq')) ((Polynomial.X_pow_dvd_iff.mp h) _ hh)
  exact Polynomial.X_pow_dvd_iff.mpr (fun i hi=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le hb))
def D5Jets (S R:Polynomial ℝ) : Prop := S.coeff 0=1 ∧
   X^10 ∣ (Polynomial.reflect 4 d5Qactual)*S^2-Polynomial.reflect 20 witnessG ∧
   X^6 ∣ (Polynomial.reflect 4 d5Qactual)*R-S
theorem d5_jets_exist : D5Jets d5S d5R := by
  unfold D5Jets
  rw [d5_Q_reciprocal,d5_G_reciprocal]
  exact ⟨by norm_num [d5S_coeff],d5_sqrt_certificate,d5_quotient_certificate⟩
theorem d5_jets_values {S R:Polynomial ℝ} (h:D5Jets S R) : S.coeff 9=-17/512 ∧ -R.coeff 5/2=-31/32 := by
  rcases h with ⟨hc,hs,hr⟩
  rw [d5_Q_reciprocal,d5_G_reciprocal] at hs
  rw [d5_Q_reciprocal] at hr
  have hd:=dvd_sub hs d5_sqrt_certificate
  have hf:(S-d5S)*(d5Qhat*(S+d5S))=(d5Qhat*S^2-d5Ghat)-(d5Qhat*d5S^2-d5Ghat):=by ring
  rw [←hf] at hd
  have hq:(d5Qhat*(S+d5S)).coeff 0≠0:=by
    norm_num [Polynomial.mul_coeff_zero,d5Qhat_coeff,d5S_coeff,hc]
  have hS:=prefix_cancel_right hq hd
  have hS6:X^6∣S-d5S:=Polynomial.X_pow_dvd_iff.mpr (fun i hi=>Polynomial.X_pow_dvd_iff.mp hS i (by omega))
  have hR:=dvd_add (dvd_sub hr d5_quotient_certificate) hS6
  have hff:(R-d5R)*d5Qhat=(d5Qhat*R-S)-(d5Qhat*d5R-d5S)+(S-d5S):=by ring
  rw [←hff] at hR
  have hQ:d5Qhat.coeff 0≠0:=by norm_num [d5Qhat_coeff]
  have hR6:=prefix_cancel_right hQ hR
  have h9:=Polynomial.X_pow_dvd_iff.mp hS 9 (by decide)
  have h5:=Polynomial.X_pow_dvd_iff.mp hR6 5 (by decide)
  rw [Polynomial.coeff_sub] at h9 h5
  have s9 : d5S.coeff 9=-17/512 := by norm_num [d5S_coeff]
  have r5 : d5R.coeff 5=31/16 := by norm_num [d5R_coeff]
  constructor <;> linarith
#print axioms d5_jets_values
end
end Ch10Closure.PairGuardsExact
