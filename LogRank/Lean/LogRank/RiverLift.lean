module

public import LogRank.RiverWeight

/-! Keep the original signal vector as the last tensor factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


def lifted (x : X → H → ℝ) (z : X → J → ℝ) (m : ℕ) (i : X) :
    Canopy.Deck J H m → ℝ := Canopy.branch z (fun _ => i) (x i) m

theorem lifted_dot (x : X → H → ℝ) (z : X → J → ℝ) (m : ℕ) (i j : X) :
    lifted x z m j ⬝ᵥ lifted x z m i = (z j ⬝ᵥ z i)^m * (x j ⬝ᵥ x i) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]; rfl
  | succ m ih =>
    change tens (z j) (lifted x z m j) ⬝ᵥ tens (z i) (lifted x z m i) = _
    rw [Grove.tens_pair,ih,pow_succ',mul_assoc]

theorem bounded_dot {v w : H → ℝ} {p : ℝ} (hv : en v ≤ p) (hw : en w ≤ p) :
    (v ⬝ᵥ w)^2 ≤ p^2 :=
  (Angle.cs v w).trans ((mul_le_mul hv hw (Angle.nn _)
    ((Angle.nn _).trans hv)).trans_eq (sq p).symm)

theorem split_one {i j : X} {z : X → J → ℝ}
    (hi : en (x i) ≤ 2) (hj : en (x j) ≤ 2)
    (ui : en (z i) ≤ 1) (uj : en (z j) ≤ 1) (m : ℕ) :
    (lifted x z m j ⬝ᵥ lifted x z m i)^2 ≤
        (η^2)^m * (x j ⬝ᵥ x i)^2 + (if η < |z j ⬝ᵥ z i| then (4:ℝ) else 0) := by
  rw [lifted_dot,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  split
  · have h₁ : (z j ⬝ᵥ z i)^2 ≤ 1 := (bounded_dot uj ui).trans_eq (one_pow _)
    apply (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) h₁)).trans
    exact (bounded_dot hj hi).trans ((by norm_num : (2:ℝ)^2 ≤ 4).trans
      (le_add_of_nonneg_left (by positivity)))
  · rename_i hg
    rw [add_zero]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hg) _

end LogRank.River
