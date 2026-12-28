module

public import LogRank.ExchangeFamily

/-! One common coordinate against every output site, with no symmetry hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}


variable [DecidableEq A] {C : A → J → Matrix I O ℝ} {c : A → ℝ}

def crossed (C : A → J → Matrix I O ℝ) (a : A) (p : J × (A → O) → ℝ) :=
  ∑ j, ∑ k, (slot a (C a k) *ᵥ atSlot p j) ⬝ᵥ (slot a (C a j) *ᵥ atSlot p k)

theorem crossed_form (C : A → J → Matrix I O ℝ) (a : A) (p : J × (A → O) → ℝ) :
    crossed C a p = p ⬝ᵥ (join (placed C a) *ᵥ p) := by
  rw [middle,lifted,crossed]
  simp only [join_mul,dotProduct_sum,swap,← mulVec_mulVec]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by rw [adjoint (M := (slot a _)ᵀ),transpose_transpose]

theorem local_bound (h : ∀ a, Bounds (C a) (c a)) (p : J × (A → O) → ℝ) :
    |∑ a, crossed C a p| ≤ (1 + ∑ a, c a) * en p := by
  have hc : 0 ≤ ∑ a, c a := sum_nonneg fun a _ => (h a).nn
  have he := en_nn p
  have hu := (separated h).total p
  simp only [crossed_form,← dotProduct_sum]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply ((Angle.cs _ _).trans (mul_le_mul_of_nonneg_left hu he)).trans
  change en p * _ ≤ _
  rw [mul_left_comm,← sq (en p),mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg _)

end LogRank.Exchange
