module

public import LogRank.ExchangeMixed

/-! Nonuniform transfer cost from the sum of the exchange terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}


theorem mixed_bound (h : ∀ a, Bounds (C a) (c a)) (p : Inputs A B J O → ℝ) (b : B) :
    (∑ a, emit C p a ⬝ᵥ pull (some b) (emit C p a)) ≤
       (1+∑ a, c a) * en p := by
  simp only [mixed_one]
  rw [sum_comm,← keep_norm p b,Finset.mul_sum]
  exact sum_le_sum fun w _ =>
    (le_abs_self _).trans (local_bound h (keep p b w))

theorem insertion_bound (h : ∀ a, Bounds (C a) (c a)) {p : Inputs A B J O → ℝ}
    (hp : SymInput p) :
    (∑ a, en (insertAll (emit C p a))) ≤
      ((Fintype.card B:ℝ)+1) *
      ((Fintype.card A:ℝ) + Fintype.card B * (1+∑ a, c a)) * en p := by
  have hbase : (∑ a, en (emit C p a)) ≤ (Fintype.card A:ℝ)*en p :=
    (sum_le_sum (s := univ) fun a _ => emit_norm h p a).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  have hm : (∑ a, ∑ b : B, emit C p a ⬝ᵥ pull (some b) (emit C p a)) ≤
      (Fintype.card B:ℝ)* ((1+∑ a, c a)*en p) := by
    rw [sum_comm]
    exact (sum_le_sum (s := univ) fun b _ => mixed_bound h p b).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  simp only [orbit_energy (symmetric_emit _ hp),← Finset.mul_sum,Finset.sum_add_distrib]
  rw [mul_assoc,add_mul _ _ (en p),mul_assoc (Fintype.card B:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add hbase hm) (by positivity)

end LogRank.Exchange
