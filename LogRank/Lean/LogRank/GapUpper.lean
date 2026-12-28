module

public import LogRank.GapFactor

/-! On the full length-two data the squared gap pays for the common positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {Z : Type} [Fintype Z] {v : Key Z 2 → ℝ} {P H C : Op Z 2} {s : ℝ}

variable {B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    {p : Inputs A B (Key Z 2) (Key Z 2) → ℝ}

theorem inv_amp (l : ℕ) : ((amp l)⁻¹)^2 = (256:ℝ)⁻¹ ^ l := by
  rw [inv_pow,amp,wt,← pow_mul,← pow_mul,
    Nat.mul_comm l (2*2),pow_mul,inv_pow]
  norm_num

theorem upper (v : Key Z 2 → ℝ) (i l : ℕ) (hp : SymInput p) :
    energy (fun _ => Exchange.pair v i l) p ≤
      Fintype.card A * (1 + (Fintype.card B:ℝ) / 256^l) * en p := by
  rw [div_eq_mul_inv,← inv_pow,← inv_amp]
  exact square_cost (gap v i l) (clear (stage_probe v i) _) hp

theorem sufficient (v : Key Z 2 → ℝ) (i l : ℕ) (hp : SymInput p)
    (h : (Fintype.card B:ℝ) ≤ 256^l) :
    energy (fun _ => Exchange.pair v i l) p ≤ 2 * Fintype.card A * en p := by
  apply (upper v i l hp).trans
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_right _ (en_nn _)
  exact mul_le_mul_of_nonneg_left (by linarith only
    [(div_le_one (show (0:ℝ) < 256^l by positivity)).mpr h]) (by positivity)

end LogRank.Gap
