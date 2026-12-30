module

public import LogRank.SobolevDiagonal
public import LogRank.SobolevSplits

/-! The squared Hilbert operator norm of weighted concatenation
is at most eight at every physical cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}


def join (Z : Type) [Fintype Z] (d : ℕ) : Matrix (Key Z d) (Duo Z d) ℝ :=
  down Z d * merge Z d * kronecker (up Z d) (up Z d)

omit [Fintype Z] in
theorem kron_diag (u v : Key Z d → ℝ) :
    kronecker (diagonal u) (diagonal v) =
      diagonal (fun p : Duo Z d => u p.1 * v p.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (diagonal u i k)*(diagonal v j l) = _
  simp [diagonal_apply,ite_mul,mul_ite,ite_and]
  split_ifs <;> rfl

theorem join_entry (z : Key Z d) (p : Duo Z d) :
    join Z d z p = merge Z d z p * ratio p.1.val.length p.2.val.length := by
  rw [join,down,up,kron_diag,mul_diagonal,diagonal_mul]
  by_cases he : z.val = p.1.val ++ p.2.val
  · rw [merge_one z _ _ he,he,List.length_append,one_mul,mul_one]
    rfl
  rw [merge_zero z _ _ he,mul_zero,zero_mul,zero_mul]

theorem join_cost : Cost (join Z d) 8 := by
  have hn (z : Key Z d) (p : Duo Z d) : 0 ≤ join Z d z p := by
    rw [join_entry]
    exact mul_nonneg (merge_nonneg z p) (ratio_pos _ _)
  have hr (z : Key Z d) : ∑ p, join Z d z p ≤ 8 := by
    simp only [join_entry,merge,of_apply,ite_mul,one_mul,zero_mul,← sum_filter]
    exact ratio_row z
  have hc (p : Duo Z d) : ∑ z, join Z d z p ≤ 1 := by
    apply le_trans _ (merge_col p)
    refine sum_le_sum fun z _ => ?_
    rw [join_entry]
    exact mul_le_of_le_one_right (merge_nonneg _ _) (ratio_le _ _)
  intro x
  have he := schur_test hn hr hc (by norm_num) x
  rw [mul_one] at he
  exact he

theorem product (x y : Coef Z d) :
    en (down Z d *ᵥ concat (up Z d *ᵥ x) (up Z d *ᵥ y)) ≤ 8 * (en x * en y) := by
  have ht := join_cost (Moment.tens x y)
  rw [join,← mulVec_mulVec,kron_tens,← mulVec_mulVec,en_pair] at ht
  exact ht

end LogRank.Square.Fast.Sobolev
