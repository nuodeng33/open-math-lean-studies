module

public import RA18.SparseFallCharge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A local bound on the simultaneous maximization forces the two moment blocks to be orthogonal. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess.Chart
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset (Finset ι)} {P : Chart T A w}

namespace Barrier
variable (hyp : P.Barrier)
include hyp

theorem orth_rows (a : ι → ℝ) : P.Cᵀ *ᵥ (P.B *ᵥ a) = 0 := by
  let y := P.B *ᵥ a
  let h := P.Cᵀ *ᵥ y
  have hu : Tendsto (fun s : ℝ => s • h) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using! (tendsto_id.smul (tendsto_const_nhds (x := h)) :
      Tendsto (fun s : ℝ => s • h) (𝓝 0) (𝓝 ((0:ℝ) • h)))
  have hh := hyp.variation a hu (tendsto_const_nhds (x := (1:ι → ℝ)))
    (fun _ => 1) (fun _ _ _ => zero_le_one) (fun _ => (P.unit_weights hyp.hn).symm)
  have hb : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s * sq y < 2 :=
    ((continuous_id.mul continuous_const : Continuous fun s : ℝ =>
      s * sq y).continuousAt.continuousWithinAt).eventually (gt_mem_nhds (by simp))
  obtain ⟨s,hs,ht,he⟩ := (small_positive.and (hb.and hh)).exists
  replace he := he.trans_eq (P.charge_unif hyp.hn a s)
  by_contra hf
  have hz : 0 < sq h := lt_of_le_of_ne (sq_nonnegative h)
    (Ne.symm (mt (sq_zero_iff h).mp hf))
  have hneg : s^2 * sq y - 2*s < 0 := by
    linarith only [mul_lt_mul_of_pos_left ht hs]
  exact (not_lt.mpr he) (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hneg hz))

theorem mass_c (i : ι) : ∑ S, P.C S i ^ 2 = w i := by
  have hh := congrFun (hyp.orth_rows (Pi.single i 1)) i
  rw [mulVec_single_one,Pi.zero_apply] at hh
  change ∑ S, P.C S i * (P.F S i - P.C S i) = 0 at hh
  have h₀ : (∑ S, P.F S i * P.C S i) = w i := by
    simp_rw [P.prod]
    rw [← mul_sum,hyp.hn i,mul_one]
  simp only [mul_sub,sum_sub_distrib,mul_comm (P.C _ i) (P.F _ i)] at hh
  simp only [pow_two]
  linarith only [hh,h₀]

theorem mass_b (i : ι) : ∑ S, P.B S i ^ 2 = 1-w i := by
  have he (S) : P.B S i ^ 2 = P.F S i ^ 2 - 2 * (P.F S i * P.C S i) +
      P.C S i ^ 2 := by
    change (P.F S i - P.C S i)^2 = _
    ring
  simp_rw [he,P.prod]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hyp.hn i,hyp.mass_c]
  ring
end Barrier
end RA18.Weight.Excess.Chart
