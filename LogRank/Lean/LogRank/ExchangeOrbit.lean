module

public import LogRank.ExchangeMoves

/-! Permuting the inserted position does not change the sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq B]

def Symmetric (q : (J × (B → J)) × I → ℝ) : Prop :=
  ∀ i j z (e : B ≃ B), q ((j,z ∘ e),i) = q ((j,z),i)

omit [Fintype J] [Fintype I] in
theorem pull_action {q : (J × (B → J)) × I → ℝ} (hq : Symmetric q)
    (b c : Option B) :
    pull c (pull b q) = pull (Equiv.swap none c b) q := by
  funext x
  cases c with
  | none => simp only [Equiv.swap_self,Equiv.refl_apply]; rfl
  | some c =>
    cases b with
    | none => rw [Equiv.swap_apply_left]; rfl
    | some b =>
      by_cases h : b = c
      · subst b
        rw [Equiv.swap_apply_right,pull_apply,pull_apply,pull_apply]
        change q (changeAt c (changeAt c x.1),x.2) = q (x.1,x.2)
        rw [twice]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
      rw [pull_apply,pull_apply,pull_apply]
      change q (changeAt b (changeAt c x.1),x.2) = q (changeAt b x.1,x.2)
      obtain ⟨hl,hr⟩ := exchange_places h x.1
      have hh : changeAt b (changeAt c x.1) =
          ((changeAt b x.1).1,(changeAt b x.1).2 ∘ Equiv.swap b c) := Prod.ext hl hr
      rw [hh,hq]

variable [Fintype B]

def insertAll (q : (J × (B → J)) × I → ℝ) := ∑ b : Option B, pull b q

omit [Fintype I] [Fintype J] in
theorem invariant {q : (J × (B → J)) × I → ℝ} (hq : Symmetric q)
    (c : Option B) : pull c (insertAll q) = insertAll q := by
  funext i
  rw [pull_apply,insertAll,Finset.sum_apply,Finset.sum_apply]
  change (∑ b : Option B, pull c (pull b q) i) = _
  simp only [pull_action hq]
  exact Equiv.sum_comp (Equiv.swap none c) (fun b => pull b q i)

theorem orbit_energy {q : (J × (B → J)) × I → ℝ} (hq : Symmetric q) :
    en (insertAll q) = ((Fintype.card B:ℝ) + 1) *
        (en q + ∑ b, q ⬝ᵥ pull (some b) q) := by
  have he : ∀ b, insertAll q ⬝ᵥ pull b q = insertAll q ⬝ᵥ q := by
    intro b
    exact (congrArg (fun v => v ⬝ᵥ pull b q) (invariant hq b).symm).trans
      (pull_pair b _ _)
  rw [en]
  conv_lhs => rhs; rw [insertAll]
  rw [dotProduct_sum]
  simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  rw [dotProduct_comm,insertAll,dotProduct_sum,Fintype.sum_option]
  rfl

end LogRank.Exchange
