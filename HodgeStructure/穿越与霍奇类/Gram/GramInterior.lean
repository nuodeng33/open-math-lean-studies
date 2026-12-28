import GramWindow
import LetterSharp

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

def flat {α : Type} (P : Matrix α α ℝ) := fun ij : α × α => P ij.1 ij.2

theorem gram_inside (x y : Z → ℝ) :
    flat (inside x) ⬝ᵥ flat (inside y) = 1 + x ⬝ᵥ y := by
  have h : flat (inside x) ⬝ᵥ flat (inside y) =
      (left x ⬝ᵥ left y)*(left (0:Z → ℝ) ⬝ᵥ left (0:Z → ℝ)) := by
    simp only [dotProduct,flat,Fintype.sum_prod_type,inside,vecMulVec_apply,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h,dot,dot]
  simp

def anchored (x : Z → ℝ) := flat (inside x) - flat (inside (0 : Z → ℝ))

theorem anchored_gram (x y : Z → ℝ) :
    anchored x ⬝ᵥ anchored y = x ⬝ᵥ y := by
  simp only [anchored,sub_dotProduct,dotProduct_sub,gram_inside,zero_dotProduct,
    dotProduct_zero]
  ring

theorem interior_read (x y : Z → ℝ) (j : ℕ) :
    reading j x y 0 = (anchored x ⬝ᵥ anchored y)^(j+1) ∧
    reading j x y 1 = (flat (inside x) ⬝ᵥ flat (inside y))^(j+1) := by
  rw [reading_eq,reading_eq,anchored_gram,gram_inside,zero_add]
  exact ⟨rfl,rfl⟩

theorem anchored_score (z : X → Z → ℝ) (c : X → ℝ) (r : ℝ) (n : ℕ) :
    score (fun i => anchored (z i)) c r n = score z c r n := by
  simp only [score,reading_eq,anchored_gram]

theorem unit_step (z : X → Z → ℝ) :
    step (fun i => flat (inside (z i))) 1 := by
  intro c
  have h := monotone_one z c (show 0 ≤ 1 by decide)
  simpa only [moment,reading_eq,step,layer,gram_inside,one_pow,one_mul] using h

/-- A boundary-only version of the exact two-value refit test. -/
def PriceTest (minimal : Bool) (k d : ℕ) (δ L R ε C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X)
    (p : Key Z d → ℝ) (h : ℝ), z x = 0 → binary z δ →
    0 < h → h ≤ ε → DegreeLE p k → p (Jet.empty _ _) = 0 → en p ≤ 1 →
    (minimal = true → NilTest.Minimal k z L p) →
    (∀ i, Jet.eval (L⁻¹ • z i) ⬝ᵥ p ∈ ({0,h} : Set ℝ)) →
    ∀ c : X → ℝ, (∑ i, c i*(Jet.eval (L⁻¹ • z i) ⬝ᵥ p))^4 ≤
        C*ε*(score z c R (d+d))^2

theorem sharp_test (minimal : Bool) (hk : 0 < k) (hd : k ≤ d) {δ L R ε C : ℝ}
    (hδ : 0 < δ) (hl : 1 ≤ L) (hr : 1 ≤ R) (he : 0 < ε) (hc : 0 ≤ C) :
    PriceTest minimal k d δ L R ε C ↔ (factor k d δ L R)^2 ≤ C*ε := by
  rw [← sharp minimal hk hd hδ hl hr he]
  constructor
  · intro h A B _ _ z x p u hx hz h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact (refit_iff z x hx p h₄ (Nat.le_add_right d d)
      L⁻¹ (zero_lt_one.trans_le hr).ne' (mul_nonneg hc he.le)).mpr
      (h z x p u hx hz h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  · intro h A B _ _ z x p u hx hz h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact (refit_iff z x hx p h₄ (Nat.le_add_right d d)
      L⁻¹ (zero_lt_one.trans_le hr).ne' (mul_nonneg hc he.le)).mp
      (h z x p u hx hz h₁ h₂ h₃ h₄ h₅ h₆ h₇)

end BoundaryGram
end
