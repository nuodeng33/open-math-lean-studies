module

public import LogRank.GapCommon

/-! The rotated operator enters quadratically when the Gram blocks are symmetric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {M : J → Matrix I O ℝ} {p : Inputs A B J O → ℝ}

theorem adjoint_row (h : Bounds M δ) (q : J × O → ℝ) :
    en (∑ j, M j *ᵥ atSlot q j) ≤ δ^2 * en q := by
  apply Square.en_dual _ (mul_nonneg (sq_nonneg _) (en_nn _))
  intro y
  let w (z : J × O) := ((M z.1)ᵀ *ᵥ y) z.2
  have hw : en w ≤ δ^2 * en y := by
    rw [Square.en_prod]
    exact h.rotated _
  have he : y ⬝ᵥ ∑ j, M j *ᵥ atSlot q j = w ⬝ᵥ q := by
    rw [dotProduct_sum,middle w]
    exact sum_congr rfl fun j _ => adjoint (M j) _ _
  rw [he]
  exact ((Angle.cs w q).trans (mul_le_mul_of_nonneg_right hw (en_nn _))).trans_eq
    (by rw [mul_right_comm]; rfl)

theorem bound_one (h : Bounds M δ) (hm : Uncrossed M)
    (p : Inputs A B J O → ℝ) (a : A) (b : B) :
    emit (fun _ => M) p a ⬝ᵥ pull (some b) (emit (fun _ => M) p a) ≤ δ^2 * en p := by
  rw [mixed_one,← keep_norm p b,Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [diagonal hm]
  exact adjoint_row (h.slot a) (keep p b w)

theorem square_cost (h : Bounds M δ) (hm : Uncrossed M) (hp : SymInput p) :
    energy (fun _ => M) p ≤
      Fintype.card A * (1 + Fintype.card B * δ^2) * en p := by
  rw [energy,div_le_iff₀ (by positivity)]
  let N := (Fintype.card B:ℝ)
  let r := (N+1)*(en p+N*(δ^2*en p))
  have ha (a : A) : en (insertAll (emit (fun _ => M) p a)) ≤ r := by
    rw [orbit_energy (symmetric_emit a hp)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add (emit_norm (fun _ => h) _ _)
    exact (sum_le_sum (s := univ) fun b _ => bound_one h hm p a b).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  apply (sum_le_sum (s := univ) fun a _ => ha a).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold r N
  ring

end LogRank.Gap
