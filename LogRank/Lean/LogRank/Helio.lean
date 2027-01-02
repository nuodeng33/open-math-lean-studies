module

public import LogRank.HelioClock

/-! Slab rotation in the physical word basis and its Brook dyadic specialization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

open Arc

theorem slab_turn (z : Fin n → Coef Z d) (c : ℝ) (hz : ∀ k, central (z k))
    {r : ℕ → ℝ} (hr : Antitone r) (hp : ∀ j, 0 < r j) (hi : i ≤ N+1) (hl : l ≤ N) :
    let V := Mica.slab kernel z c
    let f := slot V r N
    let O := (Sharp.axis V).O
    Cost (Exchange.turn (exactBand f l * changeProduct O *
      kronecker (exactBand f i) (1 : Op Z d))) (8*ceiling V r i*(r l)⁻¹) :=
  (slab_rotation z c hz).slot_turn hr hp hi hl

private theorem charges (V : Matrix I J ℝ) (hm : Angle.mass V ≤ 1) (i l : ℕ) :
    8*ceiling V reg i*(reg l)⁻¹ ≤ (64 * (16:ℝ)^l / 16^i)^2 := by
  cases i with
  | zero =>
    rw [ceiling,reg,inv_inv,amp_pow,pow_zero,div_one,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 8)).trans (by norm_num))
      (sq_nonneg _)
  | succ i =>
    rw [ceiling,reg,reg,inv_inv,amp_pow,amp_pow,pow_succ (16:ℝ) i,div_pow,mul_pow,mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (8:ℝ) ≤ 16 by norm_num) (by positivity : 0 ≤ (((16:ℝ)^i)^2)⁻¹))
      (sq_nonneg _)) (le_of_eq ?_)
    field_simp
    norm_num

theorem dyadic_turn (z : Fin n → Coef Z d) (c : ℝ) (hz : ∀ k, central (z k))
    (hm : Angle.mass (Mica.slab kernel z c) ≤ 1) (hi : i ≤ N+1) (hl : l ≤ N) :
    let V := Mica.slab kernel z c
    let f := slot V reg N
    let O := (Sharp.axis V).O
    Cost (Exchange.turn (exactBand f l * changeProduct O *
      kronecker (exactBand f i) (1 : Op Z d))) ((64 * (16:ℝ)^l / 16^i)^2) := by
  intro V f O
  exact (slab_turn z c hz (antitone_nat_of_succ_le reg_decr) reg_pos hi hl).weaken
    (charges _ hm i l)

end LogRank.Helio
