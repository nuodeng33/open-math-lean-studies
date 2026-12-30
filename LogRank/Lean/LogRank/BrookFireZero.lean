module

public import LogRank.BrookFireAdjoint
public import LogRank.BrookChainDiagonal

/-! The zero-degree term pairs with the exact weighted gradient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {v b g : I → ℝ} {Y : FieldOf I} {H : I → FieldOf I}

def leading (v b : I → ℝ) (H : I → FieldOf I) :=
  raiseOne (fun i => (v i:ℂ) • (((√(b i) : ℝ):ℂ) • H i))

theorem leading_pair (v b : I → ℝ) (hd : 0 < d)
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    bracket d Y (leading v b H) =
      ∑ i, bracket d (((v i * √(b i) : ℝ):ℂ) • part i Y) (H i) := by
  rw [leading,raiseOne,bracket_sum_right]
  refine sum_congr rfl fun i _ => ?_
  rw [← part_adjoint i hy (((hh i).smul _).smul _) le_rfl (by omega),
    bracket_smul_right,bracket_smul_right,bracket_smul_left,mul_assoc]

theorem leading_le (hd : 0 < d) (hv : ∀ i, |v i| ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hbg : ∀ i, b i ≤ g i)
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |bracket d Y (leading v b H)| ≤ √(sqMean d Y + load d g Y) * √(vsq d H) := by
  rw [leading_pair v b hd hy hh]
  refine (sum_bracket_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  refine le_trans ?_ (le_add_of_nonneg_left (sqMean_nn _))
  unfold load vsq
  refine sum_le_sum fun i _ => ?_
  rw [← bracket_self,bracket_smul_left,bracket_smul_right,bracket_self,
    ← mul_assoc,← sq,mul_pow,Real.sq_sqrt (hb i)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (hb i) (ChainBound.square_le hv i)).trans (hbg i))
    (sqMean_nn _)

end Fire
end LogRank.Square.Fast.Brook
