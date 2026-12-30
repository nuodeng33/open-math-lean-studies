module

public import LogRank.BrookChain

/-! A turned tensor bound controls multiplication on pointwise separated inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof

variable {T U : Matrix I (J × H) ℝ} {c a : ℝ}

theorem turned_pairs (ht : Cost (Exchange.turn T) c) (hc : 0 ≤ c) : PairCost T c := by
  intro x y
  apply en_dual _ (mul_nonneg hc (en_nn _))
  intro z
  rw [← Exchange.turn_dot]
  refine (Angle.cs _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ht (Moment.tens y z)) (en_nn x)).trans_eq ?_
  rw [en_pair, en_pair]
  ring

theorem add_pairs (ht : PairCost T c) (hu : PairCost U a) :
    PairCost (T+U) (2*(c+a)) := by
  intro x y
  rw [add_mulVec, mul_assoc (2:ℝ), add_mul]
  exact (en_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (ht x y) (hu x y))
    (by norm_num))

variable [DecidableEq I] {M : Matrix I (I × I) ℝ} {f s : I → ℝ}

def weighted (M : Matrix I (I × I) ℝ) (f s : I → ℝ) :=
  diagonal f * M * kronecker (diagonal s) (1 : Matrix I I ℝ)

theorem weighted_apply (M : Matrix I (I × I) ℝ) (f s : I → ℝ) (o i j : I) :
    weighted M f s o (i,j) = f o * M o (i,j) * s i := by
  rw [weighted, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [diagonal_mul, Matrix.kronecker, diagonal_apply, Matrix.one_apply, mul_ite]

theorem diagonal_bound (h : ∀ i, (f i)^2 ≤ a) : Cost (diagonal f) a := by
  intro x
  rw [en_sum, en_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem weighted_cost (hm : Cost M 16) (hf : ∀ i, (f i)^2 ≤ 1) (hs : ∀ i, (s i)^2 ≤ a)
    (ha : 0 ≤ a) : Cost (weighted M f s) (16*a) := by
  have h₁ : Cost (1 : Matrix I I ℝ) 1 := by intro x; rw [one_mulVec,one_mul]
  have h := ((diagonal_bound hf).comp hm zero_le_one).comp
    ((diagonal_bound hs).kron h₁ ha) (by norm_num)
  rw [one_mul, mul_one] at h
  exact h

theorem weighted_split (M : Matrix I (I × I) ℝ) {f s e r g p : I → ℝ}
    {u : ℝ} (hf : ∀ i, f i = e i + r i) (hs : ∀ i, s i = g i + u * p i) :
    weighted M f s = weighted M e g + weighted M (fun i => u * e i) p + weighted M r s := by
  ext o ⟨i,j⟩
  simp only [Matrix.add_apply, weighted_apply, hf, hs]
  ring

theorem weighted_pairs (hm : Cost M 16) {e r g p : I → ℝ} {u : ℝ}
    (hf : ∀ i, f i = e i + r i) (hs : ∀ i, s i = g i + u * p i)
    (he : ∀ i, (u * e i)^2 ≤ 1) (hr : ∀ i, (r i)^2 ≤ 1)
    (hp : ∀ i, (p i)^2 ≤ 1) (hb : ∀ i, (s i)^2 ≤ 2)
    (ht : Cost (Exchange.turn (weighted M e g)) (4^2 * 64^2)) :
    PairCost (weighted M f s) (2^19) := by
  rw [weighted_split M hf hs]
  have h₁ := turned_pairs ht (by norm_num)
  have h₂ := (weighted_cost hm he hp zero_le_one).pairs
  have h₃ := (weighted_cost hm hr hb (by norm_num)).pairs
  intro x y
  exact ((add_pairs (add_pairs h₁ h₂) h₃) x y).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (en_nn _))

end SourceProof

end LogRank.Square.Fast.Brook
