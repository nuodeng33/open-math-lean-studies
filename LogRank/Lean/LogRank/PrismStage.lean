module

public import LogRank.PrismImage
public import LogRank.PrismExpansion
public import LogRank.PrismCoset

/-! A parity restriction chosen before the shift. Every branch either halves the ordinary rank or expands against all future summands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Real
open scoped Classical
open LogRank.Spread LogRank.Fork LogRankConjecture
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n k r m t : ℕ} {a b : ℝ}

def rate (k : ℕ) := 4 * (k+1)^2 * 4^k

theorem height_cost (hc : log (m:ℝ) ≤ (rate k:ℝ) * log (r:ℝ)) :
    height m ≤ rate k * height r + 1 := by
  have hx : Real.logb 2 m ≤ (rate k:ℝ) * Real.logb 2 r := by
    rw [Real.logb,Real.logb,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (Real.log_nonneg (by norm_num))
  have hh := (log_height m).2.trans (add_le_add_left (hx.trans
    (mul_le_mul_of_nonneg_left (log_height r).1.le (Nat.cast_nonneg _))) 1)
  exact_mod_cast hh

theorem stage (f : Cube n → Bool) (k : ℕ) (hf : (spec f).Nonempty) :
    ∃ A : Cube n →ₗ[ZMod 2] Cube n,
      height (Fintype.card (LinearMap.ker A)) ≤ rate k * height (spec f).card + 1 ∧
      ∀ s : Cube n,
        let T := spec (fun x => f (s + A x))
        T.card ≤ (spec f).card ∧ (Expands T k ∨ 2 * T.card < (spec f).card) := by
  obtain ⟨P,_,hc,hb⟩ := dispersion (walsh_binary n) (uniformOn (spec f) hf) k
  obtain ⟨A,ha,he⟩ := walsh_adj n P
  refine ⟨A,height_cost ?_,?_⟩
  · rw [he]
    rw [cost_eq,uniform_entropy] at hc
    unfold rate
    push_cast
    exact hc
  intro s
  let T := spec (fun x => f (s + A x))
  have ht : T ⊆ (spec f).image P := spec_image f P A ha s
  refine ⟨(card_le_card ht).trans card_image_le,?_⟩
  rcases le_or_gt (spec f).card (2 * T.card) with hm|hm
  · exact Or.inl (expands_of_image hf P hb (by
      simpa only [Finset.subset_iff,mem_image] using ht) hm)
  exact Or.inr hm

theorem drops (hm : 2*t < r) (ht : 0 < t) : height t < height r := by
  have h₁ : t < 2 ^ Nat.log 2 r := by
    have hh := lt_two_height r
    rw [height,pow_succ] at hh
    omega
  exact Nat.succ_lt_succ (Nat.log_lt_of_lt_pow ht.ne' h₁)

end LogRank.Prism
