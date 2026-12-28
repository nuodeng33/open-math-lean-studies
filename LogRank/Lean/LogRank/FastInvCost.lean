module

public import LogRank.FastInvFactor
public import LogRank.FastInvMove

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h N : ℕ} {r c : ℝ} {G H P : Op Z d}

abbrev Mixer (Z : Type) (d h : ℕ) :=
  Matrix (Tape (Key Z d) h) (PairTape (Key Z d) h h) ℝ

def fused (r : ℝ) (G H : Op Z d) (f : Coef Z d) (k h : ℕ) (A : Mixer Z d h)
    (x : Tape (Key Z d) h) (g : Option (Key Z d) → ℂ) :=
  applyC A (fun p => doubled r G H f (k-h) h p g) x

def note (r : ℝ) (G H : Op Z d) (f : Coef Z d) (k h : ℕ) (A : Mixer Z d h)
    (g : Option (Key Z d) → ℂ) :=
  (mixedCoef r k h:ℂ) * coat (fused r G H f k h A) g

variable (f : Coef Z d) {A : Mixer Z d h}

theorem fused_form (r : ℝ) (G H : Op Z d) (k : ℕ) (A : Mixer Z d h)
    (x : Tape (Key Z d) h) : Form (k-h+(k-h)) (fused r G H f k h A x) :=
  Form.act (X := doubled r G H f (k-h) h)
    (fun a => Form.mul ⟨liftT r H (cuts G f h a.1) (k-h),rfl⟩
      ⟨liftT r H (cuts G f h a.2) (k-h),rfl⟩) A x

theorem fused_cost (r : ℝ) (G H : Op Z d) (k : ℕ) (hc : PairCost A c) :
    vsq N (fused r G H f k h A) ≤ 2*c * vsq N (doubled r G H f (k-h) h) := by
  rw [vsq_ce,vsq_ce,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mul_left_comm (2*c)]
  exact mul_le_mul_of_nonneg_left (complex_pairs hc
    (fun i => jets r G H f (k-h) h i (coord g))
    (fun i => jets r G H f (k-h) h i (coord g))) (prob_nn g)

theorem note_cost (r : ℝ) (G H : Op Z d) (hk : h ≤ k) (hn : k+k ≤ N) (hc : PairCost A c) :
    sqMean N (note r G H f k h A) ≤
    (mixedCoef r k h)^2 * (N:ℝ)^(h+h) * (2*c) * vsq N (doubled r G H f (k-h) h) := by
  unfold note
  rw [sqMean_smul]
  refine (mul_le_mul_of_nonneg_left
    (coat_bound (by omega : k-h+(k-h)+h+h ≤ N) (fused_form f r G H k A)) (by positivity)).trans ?_
  rw [← mul_assoc,mul_assoc _ (2*c)]
  exact mul_le_mul_of_nonneg_left (fused_cost f r G H k hc) (by positivity)

theorem note_sub (r : ℝ) (G H : Op Z d) (k : ℕ) (A B : Mixer Z d h) :
    note r G H f k h (A-B) = note r G H f k h A - note r G H f k h B := by
  funext g
  simp only [note,coat,cover,fused,applyC_sub,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem coupon_diff (r : ℝ) (G H P : Op Z d) (k h : ℕ) :
    coupon r G H f k h - coupon r (G*P) H f k h =
      note r G H f k h (stack (shared H) h -
        stack (shared H * kronecker Pᵀ Pᵀ) h) := by
  rw [note_sub]
  unfold coupon
  rw [joined_move]
  rfl

end LogRank.Square.Fast
