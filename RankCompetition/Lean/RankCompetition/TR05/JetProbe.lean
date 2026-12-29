module

public import RankCompetition.TR05.JetResidue
public import Mathlib.Algebra.Polynomial.Taylor

/-!
A multiplier recovers an evaluation at the marked root.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

/-- Multiples of the two-root polynomial are invisible. -/
theorem killed (a b : ℕ) (z s : ℝ) (hc : (a+1:ℝ)*z = b*s) {p : ℝ[X]}
    (hp : (X-C z)^(a+1)*(X+C s)^b ∣ p) :
    extractAt (a+1+b) z s p = 0 := by
  let P := (X-C z)^(a+1)*(X+C s)^b
  have e (j : ℕ) : extractAt (a+1+b) z s (P * (X+C s)^j) = 0 := by
    simpa only [P,pow_add,mul_assoc] using shifted_zero a b j z s hc
  obtain ⟨g,rfl⟩ := hp
  change extractAt (a+1+b) z s (P*g) = 0
  have ee : taylor s (taylor (-s) g) = g := by rw [taylor_taylor,add_neg_cancel,taylor_zero]
  conv_lhs => rw [← ee]
  generalize taylor (-s) g = f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,mul_add,map_add,hf,hg,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,taylor_apply,mul_comp,C_comp,X_pow_comp,
      mul_left_comm,extract_C,e,mul_zero]

def probe (a b : ℕ) (z s : ℝ) := (X-C z)^a * (X+C s)^b

theorem probe_lead (a b : ℕ) (z s : ℝ) :
    extractAt (a+1+b) z s (probe a b z s) = 1 := by
  have h₀ : Monic (X+C s) := by simpa using (monic_X_sub_C (-s))
  have hm : Monic (probe a b z s) := ((monic_X_sub_C z).pow a).mul (h₀.pow b)
  have hd : (probe a b z s).natDegree = a+b := by
    unfold probe
    rw [natDegree_mul ((monic_X_sub_C z).pow a).ne_zero (h₀.pow b).ne_zero]
    simp
  have he (p : ℝ[X]) (hp : p.natDegree ≤ a+b) :
      extractAt (a+1+b) z s p = extractAt (a+1+b) z 0 p := by
    rw [← sum_monomial_eq p]
    simp only [Polynomial.sum,map_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' := (le_natDegree_of_mem_supp n hn).trans hp
    rw [← C_mul_X_pow_eq_monomial,extract_C,extract_C,extract_pow,extract_pow,
      moment_low _ _ (by omega),moment_low _ _ (by omega)]
  rw [he _ hd.le,show a+1+b = a+b+1 by omega,extract_base,← hd]
  exact hm.coeff_natDegree

theorem probe_eval (a b : ℕ) (z s : ℝ) (hc : (a+1:ℝ)*z = b*s) (p : ℝ[X]) :
    extractAt (a+1+b) z s (probe a b z s * p) = p.eval z := by
  have hz : X-C z ∣ p-C (p.eval z) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  have he := killed a b z s hc (p:=probe a b z s*(p-C (p.eval z))) (by
    rw [pow_succ, mul_right_comm]
    exact mul_dvd_mul_left _ hz)
  rw [mul_sub,map_sub,mul_comm _ (C _),extract_C,probe_lead,mul_one] at he
  exact sub_eq_zero.mp he

end RankCompetition.TR05.Jet
