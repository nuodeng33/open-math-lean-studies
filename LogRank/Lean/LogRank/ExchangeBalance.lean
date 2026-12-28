module

public import LogRank.ExchangeSecondCost

/-! Sum of the mixed identities off the diagonal. -/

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

variable {p : Inputs A B J O → ℝ}


/-- Drop the diagonal on both sides of the bilinear formula. -/
theorem move_diagonal (f g : A → A → ℝ) (h : ∀ a d, a ≠ d → f a d = g a d) :
    (∑ a, ∑ d, f a d) + ∑ a, g a a = (∑ a, ∑ d, g a d) + ∑ a, f a a := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h₁ : g a a = ∑ d, if a = d then g a a else 0 := by simp
  have h₂ : f a a = ∑ d, if a = d then f a a else 0 := by simp
  rw [h₁,h₂,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases e : a = d
  · subst d
    rw [ite_eq_left rfl,ite_eq_left rfl,add_comm]
  rw [ite_eq_right e,ite_eq_right e,h _ _ e]

def total (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) :=
  ∑ b, ∑ w, en (∑ a, join (placed C a) *ᵥ keep p b w)

theorem total_pair (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) :
    (∑ a, ∑ d, pairSum C p a d) = total C p := by
  unfold pairSum total
  simp only [en,sum_dotProduct,dotProduct_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]

omit [DecidableEq A] in
theorem sum_image (f : A → V → ℝ) :
    (∑ a, ∑ d, f a ⬝ᵥ f d) = en (∑ a, f a) := by
  simp only [en,sum_dotProduct,dotProduct_sum]
  rw [sum_comm]

theorem balance (C : A → J → Matrix I O ℝ) (hp : SymInput p) :
    ((Fintype.card B:ℝ)+1) * (en (∑ a, before C p a) + total C p) +
        ∑ a, en (after C p a) =
      en (∑ a, after C p a) +
        ((Fintype.card B:ℝ)+1) * ((∑ a, en (before C p a)) + ∑ a, pairSum C p a a) := by
  have he := move_diagonal
    (fun a d => ((Fintype.card B:ℝ)+1) * (before C p a ⬝ᵥ before C p d + pairSum C p a d))
    (fun a d => after C p a ⬝ᵥ after C p d)
    (fun a d h => (other_site C hp h).symm)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,total_pair,sum_image] at he
  exact he

end LogRank.Exchange
