module

public import LogRank.ArcBandFlag
public import LogRank.ArcBandOrthogonal

/-! Dyadic triangular truncation loses at most one operator norm per scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Matrix Finset PairBand
open scoped Classical

namespace Flag
variable {I J : Type} [Fintype I] [Fintype J]
    (F : Flag I) (H : Flag J) {A : Matrix I J ℝ} {t : ℝ}

theorem span_sum (a n : ℕ) :
    ∑ i ∈ Finset.range n, F.span (a+i) (a+i+1) = F.span a (a+n) := by
  simpa only [span,← Nat.add_assoc,Nat.add_zero] using
    sum_range_sub (fun i => F.atLevel (a+i)) n

theorem triangle_add (A : Matrix I J ℝ) (a n m : ℕ) :
    F.triangle H A a (n+m) = F.triangle H A a n + F.triangle H A (a+n) m +
      F.span (a+n) (a+n+m) * A * H.span a (a+n) := by
  rw [triangle,sum_range_add,add_assoc]
  change F.triangle H A a n + _ = _
  congr 1
  rw [← F.span_sum (a+n) m,Matrix.sum_mul,Matrix.sum_mul,triangle,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.add_assoc,← Matrix.mul_add]
  simp only [span,sub_add_sub_cancel]

theorem cost_triangle (ht : 0 ≤ t) (hA : Cost A (t^2)) (a : ℕ) {n p : ℕ}
    (hn : n ≤ 2^p) : Cost (F.triangle H A a n) ((t*(p+1:ℝ))^2) := by
  induction p generalizing a n with
  | zero =>
    rw [pow_zero] at hn
    rw [Nat.cast_zero,zero_add,mul_one]
    rcases hn.eq_or_lt with h|h
    · rw [h,triangle,sum_range_one,Nat.add_zero]
      exact cost_sandwich (F.ortho_span (Nat.le_succ _)) (H.ortho_span (Nat.le_succ _))
        (sq_nonneg _) hA
    rw [Nat.lt_one_iff.mp h,triangle,range_zero,sum_empty]
    intro x
    rw [zero_mulVec,Compression.en,dotProduct_zero]
    exact mul_nonneg (sq_nonneg _) (Compression.en_nn _)
  | succ p ih =>
    rw [pow_succ,mul_two] at hn
    let u := min n (2^p)
    let w := n-u
    have hu : u ≤ 2^p := min_le_right _ _
    have hw : w ≤ 2^p := by unfold w u; omega
    have he : u+w = n := Nat.add_sub_of_le (min_le_left _ _)
    have h := cost_blocks (F.ortho (a+u)) (H.ortho (a+u)) (ih a hu) (ih (a+u) hw)
      (F.left_keep H A a u) (F.left_kill H A (a+u) w)
      (F.right_keep H A a u) (F.right_kill H A (a+u) w)
    have h' := cost_sandwich (F.ortho_span (Nat.le_add_right (a+u) w))
      (H.ortho_span (Nat.le_add_right a u)) (sq_nonneg _) hA
    rw [← he,triangle_add,Nat.cast_succ,
      show t*((p:ℝ)+1+1) = t*(p+1:ℝ)+t by ring]
    exact cost_add_sq (by positivity) ht h h'

end Flag
end LogRank.Square.Fast.Arc
