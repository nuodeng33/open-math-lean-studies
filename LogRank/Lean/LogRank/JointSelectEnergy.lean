module

public import LogRank.JointSelectRows

/-! Condition on one letter. The two charges average back with their own marginal weights, including empty fibers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
variable {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] {U : Finset (W X (s+1))} {i : X}

theorem wt_nn (U : Finset (W X (s+1))) (i : X) : 0 ≤ wt U i := by
  unfold wt
  positivity

theorem tail_pos (hi : 0 < wt U i) : (tails U i).Nonempty := by
  by_contra h
  simp [wt,not_nonempty_iff_eq_empty.mp h] at hi

theorem price_nn {a : W X (s+1) → ℝ} (ha : ∀ x, 0 ≤ a x) (i : X) :
    0 ≤ price U a i := av_nn (fun x => ha (Fin.cons i x)) _

theorem price_sum (U : Finset (W X (s+1))) (a : W X (s+1) → ℝ) :
    ∑ i, wt U i * price U a i = (Fintype.card X:ℝ) * av U a := by
  have h (i : X) : wt U i * price U a i =
      (Fintype.card X:ℝ) * (∑ w ∈ tails U i, a (Fin.cons i w))/U.card := by
    rcases (tails U i).eq_empty_or_nonempty with he|he
    · simp [wt,price,av,he]
    have hp : ((tails U i).card:ℝ) ≠ 0 := by exact_mod_cast he.card_pos.ne'
    rw [wt,price,av,div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ hp]
  simp only [h,← sum_div,← mul_sum,by_head,av,mul_div_assoc]

theorem tail_prop [Nonempty X] (hu : U.Nonempty) (i : X) :
    prop (tails U i) = wt U i * prop U := by
  have hp : (U.card:ℝ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
  simp only [prop,wt,W,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,pow_succ]
  field_simp

theorem prop_nn (U : Finset X) : 0 ≤ prop U := by unfold prop; positivity

end LogRank.JointSelect
