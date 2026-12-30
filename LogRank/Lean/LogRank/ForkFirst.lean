module

public import LogRank.ForkTransfer

/-! Choose the projection once, before the other law is specified. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

def firstBill (n : ℕ) := ((n:ℝ)+1)*((n:ℝ)+1)*(2:ℝ)^(n+1)*2^n

theorem bill_large (n : ℕ) : 1 ≤ firstBill n := by
  have hn : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  unfold firstBill
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hn hn) (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))

theorem empty_noise (G : Type) [Fintype G] [AddCommGroup G] :
    ∃ v : Law G, R v v = 0 ∧ H v = 0 := by
  let v := uniformOn ({0} : Finset G) (singleton_nonempty _)
  have hv : H v = 0 := by
    have he : supp v ⊆ ({0} : Finset G) := by
      intro x hx
      by_contra hn
      rw [mem_supp] at hx
      rw [mem_singleton] at hn
      simp [v,uniformOn,hn] at hx
    have hl := entropy_supp v he
    rw [card_singleton,Nat.cast_one,log_one] at hl
    exact le_antisymm hl (entropy_nn v)
  refine ⟨v,?_,hv⟩
  unfold R
  linarith only [hv,entropy_nn (plus v v),entropy_add v v]

theorem first (p : Law G) (n : ℕ) :
    ∃ v : Law G, R v v = 0 ∧ H v ≤ 2 * firstBill n * H p ∧
      ∀ w : Law G, R w w = 0 →
        firstBill n * (Fork.loss (plus p v) w - H v) ≤ H w - H v := by
  obtain ⟨z,hz,he⟩ := empty_noise G
  obtain ⟨v,hv,hcost,hreg⟩ := prepare p z hz 0 (bill_large n)
  refine ⟨v,hv.1,?_,hreg 0 (le_refl _)⟩
  rw [he,sub_zero,zero_add,pow_one] at hcost
  exact hcost.trans_eq (by ring)

theorem rate_le (n : ℕ) : ((n:ℝ)+1) * rate n ≤ 3084 := by
  rw [rate,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end LogRank.Fork
