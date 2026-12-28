module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalOuter
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

/-- Mass of a small set of actual pivot values, retaining repeated
empirical labels and arbitrary real probability weights. -/
def setMass {A : Type} [Fintype A] (w : A → ℝ) (x : A → ℤ) (S : Finset ℤ) : ℝ :=
  ∑ a, if x a ∈ S then w a else 0

/-- For a first forbidden set and a second forbidden set that may
depend on the first input value, the rejection mass under the true
independent product law has the expected additive upper bound.
The conditional exclusions supplied by actual LOCAL-FLAG can be
inserted into this theorem without assuming that both exclusion sets
were fixed independently of one another. -/
theorem forbidden_pair_mass (w : A → ℝ) (x : A → ℤ) (v : B → ℝ) (y : B → ℤ)
    (F : Finset ℤ) (G : ℤ → Finset ℤ) (c d : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (hF : setMass w x F ≤ c) (hG : ∀ a, setMass v y (G a) ≤ d) :
    (∑ p : A × B, if x p.1 ∈ F ∨ y p.2 ∈ G (x p.1) then prodWeight w v p else 0) ≤ c+d := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, ∑ b, ((if x a ∈ F then w a*v b else 0)+
        (if y b ∈ G (x a) then w a*v b else 0)) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      unfold prodWeight
      by_cases h₁ : x a ∈ F <;> by_cases h₂ : y b ∈ G (x a) <;> simp [h₁,h₂, mul_nonneg (hw a) (hv b)]
    _ = (setMass w x F) + ∑ a, w a * setMass v y (G (x a)) := by
      unfold setMass
      simp_rw [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro a _
        by_cases ha : x a ∈ F <;> simp [ha,← mul_sum,hvm]
      · apply sum_congr rfl
        intro a _
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        by_cases hb : y b ∈ G (x a) <;> simp [hb]
    _ ≤ c + ∑ a, w a*d := add_le_add hF
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hG _) (hw a))
    _ = _ := by rw [← sum_mul,hm,one_mul]

/-- Directly apply actual small-set cap bound C(|S|+s)/W to the two
conditional forbidden lists, whose combined cardinal budget is e.
The two parent sizes may differ (merge). The larger reciprocal size can
be absorbed by using the smaller lower bound W for both parent sizes. -/
theorem forbidden_pair_smallset (w : A → ℝ) (x : A → ℤ) (v : B → ℝ) (y : B → ℤ)
    (F : Finset ℤ) (G : ℤ → Finset ℤ) (p q e : ℕ) (C W s : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (hC : 0 ≤ C) (hW : 0 < W)
    (hbudget : p+q ≤ e)
    (hF : F.card ≤ p) (hG : ∀ a, (G a).card ≤ q)
    (hsmall₁ : ∀ S, S.card ≤ p → setMass w x S ≤ C*((S.card:ℝ)+s)/W)
    (hsmall₂ : ∀ S, S.card ≤ q → setMass v y S ≤ C*((S.card:ℝ)+s)/W) :
    (∑ u : A × B, if x u.1 ∈ F ∨ y u.2 ∈ G (x u.1) then prodWeight w v u else 0) ≤
      C*((e:ℝ)+2*s)/W := by
  have hF' := (hsmall₁ F hF).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (show (F.card : ℝ) ≤ (p : ℝ) by exact_mod_cast hF) _) hC) hW.le)
  have hG' (a : ℤ) := (hsmall₂ (G a) (hG a)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (show ((G a).card : ℝ) ≤ (q : ℝ) by exact_mod_cast hG a) _) hC) hW.le)
  refine (forbidden_pair_mass w x v y F G _ _ hw hm hv hvm hF' hG').trans ?_
  have hb : (p:ℝ)+(q:ℝ) ≤ e := by exact_mod_cast hbudget
  calc
    _ = C*((p:ℝ)+q+2*s)/W := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hb _) hC) hW.le

end
end MultiplicationBudget.RollingFourier
