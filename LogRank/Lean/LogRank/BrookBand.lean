module

public import LogRank.BrookBandTurn
public import LogRank.BrookBandPrice

/-! Reverse any single input band against a strictly earlier output band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev
variable {N i l : ℕ}

theorem band_piece (v : Coef Z d) (N i l : ℕ) :
    exactBand (band v N) l * changeProduct (Q v) *
        kronecker (exactBand (band v N) i) (1 : Op Z d) =
      (Q v * exactBand (band v N) l)ᵀ * product Z d *
        kronecker (Q v * exactBand (band v N) i) (Q v) := by
  apply ext_tens
  intro x y
  rw [← mulVec_mulVec,kron_tens,one_mulVec,← mulVec_mulVec,changeProduct_apply,
    ← mulVec_mulVec,kron_tens,← mulVec_mulVec,transpose_mul,exactBand_symm,
    ← mulVec_mulVec,← mulVec_mulVec]

theorem band_turn (hv : central v) (hl : l < i) (hi : i ≤ N+1) :
    Cost (Exchange.turn (exactBand (band v N) l * changeProduct (Q v) *
        kronecker (exactBand (band v N) i) (1 : Op Z d)))
      ((64 * (16:ℝ)^l / 16^i)^2) := by
  obtain ⟨C,hC,hc⟩ := exact_output v (show l ≤ N by omega)
  cases i with
  | zero => omega
  | succ j =>
    rw [band_piece]
    refine (weighted_turn_cost hv hC (exact_input v N j) hc (Q_short v) (reg_pos _).le).weaken ?_
    rw [reg,amp_pow,amp_pow,pow_succ (16:ℝ) j,div_pow,mul_pow,mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ 16 by norm_num) (by positivity : 0 ≤ (((16:ℝ)^j) ^ 2)⁻¹))
      (sq_nonneg _)) (le_of_eq ?_)
    rw [div_eq_mul_inv,mul_inv]
    ring

end LogRank.Square.Fast.Brook
