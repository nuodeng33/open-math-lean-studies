module

public import LogRank.TraceCapResidual

/-! One residual estimate pays for either excess length or excess weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem broad_close (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*W) z x) {ε : ℝ} (ht : (D+1)*en (missed w W j v) ≤ ε^2) :
    let M := hankel (truncate (h.trans hd) (low w W v))
    Cost (M - squeeze h (F₀ w W z x) * M) (ε^2) := by
  intro M
  rw [residual h hd hd' hv]
  have hh : Cost (-(snapshot hd (missed w W j v))) (ε^2) := by
    apply (mass_cost _).weaken
    rw [show Angle.mass (-(snapshot hd (missed w W j v))) = Angle.mass (snapshot hd (missed w W j v))
      by simp only [Angle.mass_sum,Matrix.neg_apply,neg_sq]]
    exact ((snapshot_mass _ _).trans (hankel_mass _)).trans ht
  have ho : Moment.Contractive (1-F₀ (d := d) w W z x) := by
    intro v
    rw [Moment.test,sub_mulVec,one_mulVec]
    exact proj_residual (F₀_symm ..) (F₀_idem ..) v
  have hu := keyPad_short Z h
  have hc := cost_one (deep_comp hu.trans ho)
  have hg : Moment.Contractive (keyPad Z h * screen w W j) := deep_comp hu screen_short
  simpa only [one_mul,mul_one] using
    (hc.comp hh zero_le_one).comp (cost_one hg) (by positivity)

def Scaled (r : Z → ℝ) (w : Z → ℕ) (W j D : ℕ) (ε : ℝ) :=
  (∀ i, 1 ≤ r i) ∧ ∀ a : Key Z D,
    j < a.val.length ∨ W < wt w a → (D:ℝ)+1 ≤ ε^2 * Jet.eval r a ^ 2

variable {r : Z → ℝ}

theorem tail (hr : Scaled r w W j D ε) (v : Key Z D → ℝ) (hv : en v ≤ 1) :
    ((D:ℝ)+1)*en (missed w W j (attenuate r v)) ≤ ε^2 := by
  apply le_trans _ (mul_le_of_le_one_right (sq_nonneg ε) hv)
  rw [en_sum,en_sum,mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [missed]
  split
  · next ha =>
    have ht := zero_lt_one.trans_le (eval_ge hr.1 a)
    rw [attenuate,div_pow,← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    exact (mul_le_mul_of_nonneg_right (hr.2 a ha) (sq_nonneg (v a))).trans_eq
      (by ring)
  · rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity

end LogRank.Grade.TraceCap
