module

public import LogRank.BrookSplit
public import LogRank.BrookBandBasis

/-! Exact comultiplication of the rotated physical letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {Z I : Type} [Fintype Z] {d k : ℕ}

def letterWord (U : Op Z d) (i : Key Z d) : R₁ Z d :=
  (coeff₁ Z d).symm ((letter U).col i)

@[simp] theorem coeff₁_letterWord (U : Op Z d) (i : Key Z d) :
    coeff₁ Z d (letterWord U i) = (letter U).col i :=
  (coeff₁ Z d).apply_symm_apply _

@[simp] theorem letterWord_positive (U : Op Z d) (i : Key Z d) :
    letterWord U i ∈ positive₁ Z d := by
  rw [mem_positive₁,coeff₁_letterWord]
  exact letter_zero U i

theorem shared_half (H : Matrix (Key Z (k+k)) I ℝ) (i : I) (a b : Key Z k) :
    shared H i (widenWord a,widenWord b) =
      H (joinWord a b) i * (present (widenWord a) * present (widenWord b)) := by
  rw [shared_entry,Matrix.mul_apply]
  simp only [transpose_apply,mul_comm (H _ i) (merge _ _ _ _)]
  rw [merge_read (widenWord a) (widenWord b)
    (Nat.add_le_add a.property b.property) (fun x => H x i)]
  rfl

theorem join_eq_shared (H : Matrix (Key Z (k+k)) I ℝ) (i : I)
    (hi : H (empty Z (k+k)) i = 0) (a b : Key Z k) :
    H (joinWord a b) i =
      H (widenWord a) i * Jet.one Z k b + Jet.one Z k a * H (widenWord b) i +
        shared H i (widenWord a,widenWord b) := by
  rw [shared_half]
  by_cases ha : a = empty Z k <;> by_cases hb : b = empty Z k <;>
    simp [Jet.one,present,ha,hb,hi]

theorem split_letterWord {U : Op Z (k+k)} (h : U * Uᵀ = 1) (i : Key Z (k+k)) :
    split Z k (letterWord U i) =
      left Z k (letterWord U i) + right Z k (letterWord U i) +
        ∑ p : Duo Z (k+k), changeProduct U i p •
          (left Z k (letterWord U p.1) * right Z k (letterWord U p.2)) := by
  apply (coeff₂ Z k).injective
  funext ⟨a,b⟩
  simp only [coeff₂_split,coeff₁_letterWord,col_apply,map_add,Pi.add_apply,
    coeff₂_left,coeff₂_right,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    coeff₂_left_mul_right]
  rw [join_eq_shared (letter U) i (letter_zero U i),letter_shared h,Matrix.mul_apply]
  rfl

theorem split_letterWord_Q (v : Coef Z (k+k)) (i : Key Z (k+k)) :
    split Z k (letterWord (Q v) i) =
      left Z k (letterWord (Q v) i) + right Z k (letterWord (Q v) i) +
        ∑ p : Duo Z (k+k), changeProduct (Q v) i p •
          (left Z k (letterWord (Q v) p.1) * right Z k (letterWord (Q v) p.2)) :=
  split_letterWord (Q_left v) i

end LogRank.Square.Fast.Brook
