module

public import LogRank.TruncatedFit

/-! The derivative at the left endpoint of [0,1/2] is bounded
by the degree of the retained part, with a coefficient penalty.
This works independently of the actual polynomial degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

open Polynomial.Chebyshev

def arg : ℝ[X] := C (1/4:ℝ)*(1-X)

theorem arg_interval {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    arg.eval u ∈ Set.Icc (0:ℝ) (1/2) := by
  simp only [arg,eval_mul,eval_C,eval_sub,eval_one,eval_X]
  exact ⟨by linarith [hu.2],by linarith [hu.1]⟩

theorem arg_derivative (P : ℝ[X]) :
    (derivative (P.comp arg)).eval 1 = -(1/4:ℝ)*P.coeff 1 := by
  have h₁ : arg.eval 1 = 0 := by simp [arg]
  have h₂ : (derivative arg).eval 1 = -(1/4:ℝ) := by simp [arg]
  rw [derivative_comp,eval_mul,h₂,eval_comp,h₁,← coeff_zero_eq_eval_zero,coeff_derivative]
  simp

theorem end_upper (hd : P.natDegree ≤ d) (hb : 0 < b)
    (h : ∀ t ∈ Set.Icc (0:ℝ) (1/2), |P.eval t| ≤ b) :
    P.coeff 1 ≤ 4*(d:ℝ)^2*b := by
  let Q := C (-b⁻¹) * P.comp arg
  have hg : Q.degree ≤ d := by
    have harg : arg.natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    have he : Q.natDegree ≤ d := (natDegree_C_mul_le _ _).trans
      (natDegree_comp_le.trans ((Nat.mul_le_mul hd harg).trans (by simp)))
    exact degree_le_natDegree.trans (by exact_mod_cast he)
  have hr (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : |Q.eval u| ≤ 1 := by
    unfold Q
    rw [eval_mul,eval_C,eval_comp,abs_mul,abs_neg,abs_inv,abs_of_pos hb]
    exact (inv_mul_le_iff₀ hb).mpr (by rw [mul_one];exact h _ (arg_interval hu))
  have he := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl hg hr
  simp only [Function.iterate_one,Q,derivative_C_mul,arg_derivative,eval_mul,eval_C,
    T_derivative_eq_U,eval_intCast,U_eval_one] at he
  push_cast at he
  field_simp at he
  linarith

theorem bounded_slope (hd : 0 < d) (hm : 0 ≤ M) (hc : ∀ j, |P.coeff j| ≤ M)
    (hp : ∀ a ∈ Set.Icc (0:ℝ) (1/2), |P.eval a| ≤ 1) :
    |P.coeff 1| ≤ 4*(d:ℝ)^2*(1 + M/2^d) := by
  have hh := initial_bound (d := d) hm hc hp
  have hb : 0 < 1+M/2^d := by positivity
  have he := end_upper (initial_degree P d) hb hh
  have hn := end_upper (P := -initial P d)
    (d := d) (by simpa using initial_degree P d) hb (fun a ha => by simpa using hh a ha)
  rw [coeff_one P hd] at he
  rw [coeff_neg,coeff_one P hd] at hn
  exact abs_le.mpr ⟨by linarith,he⟩

end LogRank.Saddle
