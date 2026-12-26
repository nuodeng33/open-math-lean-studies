module

public import SignCompetition.Shape
public import SignCompetition.Necessary

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget

namespace SignCompetition.Four

/-- Completing the square absorbs the degree-eight term of the remainder.
The two remaining free high coefficients of the difference are F and G. -/
theorem centered_model {q : Poly} (hq : Feasible 4 q) (h16 : q.coeff 16 = 1)
    (h15 : q.coeff 15 = 0) :
    ∃ (h : Top) (r : Low) (α e F G : ℝ), ∀ x : ℝ, q.eval x = model h r α e F G x := by
  obtain ⟨H, D, Q, hH, hH8, hH7, hD, hD3, hQ, hQ3, heq⟩ := centered_necessary hq h16 h15
  let e := D.coeff 4
  let F := D.coeff 2 - e * H.coeff 6 / 2
  let G := D.coeff 1 - e * H.coeff 5 / 2
  let α := H.coeff 3 - H.coeff 6 * H.coeff 5 / 2
  let h : Top := ![H.coeff 0 - e^2/2, H.coeff 1, H.coeff 2, H.coeff 3,
    H.coeff 4, H.coeff 5, H.coeff 6]
  let r : Low := ![
    e^2 * H.coeff 0 - e^4/4 - (D.coeff 0)^2 + Q.coeff 0,
    e^2 * H.coeff 1 - 2 * D.coeff 0 * D.coeff 1 + Q.coeff 1,
    e^2 * H.coeff 2 - 2 * D.coeff 0 * D.coeff 2 - (D.coeff 1)^2 + Q.coeff 2,
    0,
    e^2 * H.coeff 4 - 2 * D.coeff 0 * e - (D.coeff 2)^2 + Q.coeff 4]
  refine ⟨h, r, α, e, F, G, fun x => ?_⟩
  have hs : high h α x = H.eval x - e^2/2 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hH)]
    norm_num [high, h, α, Finset.sum_range_succ, hH8, hH7]
    ring
  have hr : low h r (-2*e*F) (-2*e*G) (α*e^2-2*F*G) x =
      e^2 * H.eval x - e^4/4 - (D.eval x)^2 + Q.eval x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hH),
      eval_eq_sum_range' (Nat.lt_succ_of_le hD), eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
    norm_num [low, h, r, α, F, G, e, Finset.sum_range_succ, hH8, hH7, hD3, hQ3]
    ring
  rw [heq, eval_add, eval_sub, eval_pow, eval_pow, model, shape, hs, hr]
  ring

/-- Shift to the monic centered chart, then return to the original input. -/
theorem full_model {p : Poly} (hp : Feasible 4 p) (hl : p.coeff 16 ≠ 0) :
    ∃ (a : ℝ) (h : Top) (r : Low) (α e F G : ℝ), ∀ x : ℝ,
      p.eval x = p.coeff 16 * model h r α e F G (x+a) := by
  let a := p.coeff 15 / (16 * p.coeff 16)
  let q := C (p.coeff 16)⁻¹ * taylor (-a) p
  have hq : Feasible 4 q := by
    have hx : Feasible 0 (X + C (-a)) :=
      ⟨_, Built.start, Submodule.add_mem _ Built.start.x_mem (Built.start.const_mem _)⟩
    obtain ⟨S, hS, hs⟩ := hx.comp hp
    exact ⟨S, hS, scale _ hs⟩
  have hd : p.natDegree ≤ 16 := hp.bound
  have h16 : q.coeff 16 = 1 := by
    have hh : (hasseDeriv 16 p).natDegree < 1 :=
      (natDegree_hasseDeriv_le p 16).trans_lt (by omega)
    unfold q
    rw [coeff_C_mul, taylor_coeff, eval_eq_sum_range' hh]
    norm_num [Finset.sum_range_succ, hasseDeriv_coeff, hl]
  have h15 : q.coeff 15 = 0 := by
    have hh : (hasseDeriv 15 p).natDegree < 2 :=
      (natDegree_hasseDeriv_le p 15).trans_lt (by omega)
    unfold q
    rw [coeff_C_mul, taylor_coeff, eval_eq_sum_range' hh]
    apply mul_eq_zero_of_right
    norm_num [Finset.sum_range_succ, hasseDeriv_coeff, show Nat.choose 16 15 = 16 by decide]
    rw [show 16 * p.coeff 16 * a = p.coeff 15 from
      mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hl), add_neg_cancel]
  obtain ⟨h, r, α, e, F, G, he⟩ := centered_model hq h16 h15
  refine ⟨a, h, r, α, e, F, G, fun x => ?_⟩
  rw [← he]
  unfold q
  rw [eval_mul, eval_C, taylor_eval, add_neg_cancel_right, mul_inv_cancel_left₀ hl]

end SignCompetition.Four
