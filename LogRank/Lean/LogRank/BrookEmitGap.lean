module

public import LogRank.BrookEmitMove

/-! One step of moving a creation through the second word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ}

/-- Twice the difference between the original pairing and its term without contractions. -/
def commutatorGap (d : ℕ) (X : Tape I n → FieldOf I) (Y : Tape I h → FieldOf I) :=
  2 * (bracket d (raiseMany X) (raiseMany Y) - wordCross d X Y)

theorem commutatorGap_step {X : Tape I (n+1) → FieldOf I} {Y : Tape I h → FieldOf I}
    (hx : ∀ x, Within k (X x)) (hy : ∀ y, Within m (Y y))
    (hk : k+(n+1) ≤ d) (hm : m+h ≤ d) :
    commutatorGap d X Y =
      (∑ i, commutatorGap d (fun x => X (Match.cons i x)) (fun y => part i (Y y))) +
      2 * ∑ i, bracket d (raiseMany (fun x => X (Match.cons i x))) (meetLetter i Y) := by
  have h (i : I) := within_raiseMany (fun x => hx (Match.cons i x))
  rw [commutatorGap,raiseMany_succ,raiseOne_adjoint h (within_raiseMany hy) hk hm,
    wordCross_succ]
  simp only [part_raiseMany _ hy,bracket_add_right,sum_add_distrib,commutatorGap,
    ← Finset.mul_sum,sum_sub_distrib]
  ring

theorem gap_step_le (n : ℕ) {A C D X Y Z : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hz : Z ≤ D*Y) :
    (n:ℝ) * (A*X + C*D^(n-1)*Z) + (A*X + C*D^n*Y) ≤
      ((n:ℝ)+1)*(A*X + C*D^n*Y) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,add_mul,one_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (Nat.cast_nonneg _)) le_rfl
    refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C*D^n)).trans_eq ?_
    rw [pow_succ]
    ring

end LogRank.Square.Fast.Brook
