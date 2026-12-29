import SlotStar
import SlotThreshold

noncomputable section
open Finset
namespace SlotCharge

def origin : Label := (0,0)

def sideWeight (δ : ℝ) (b : Label) : ℝ :=
    ((if b = origin then (16 : ℝ) else 0) + 4 * δ * Q b) * Q b

theorem QSquare : ∀ b, Q b * Q b = (1:ℤ) := by decide

theorem simpler (δ : ℝ) (b : Label) :
    sideWeight δ b = (if b = origin then (16:ℝ) else 0) + 4*δ := by
  have h : (Q b:ℝ) * Q b = 1 := by exact_mod_cast QSquare b
  unfold sideWeight
  by_cases e : b = origin
  · subst b
    norm_num [origin,Q,q0]
  rw [ite_eq_right e,zero_add,mul_assoc,h,mul_one,zero_add]

theorem sumLeaves (δ : ℝ) : ∑ b, sideWeight δ b = 16+64*δ := by
  simp only [simpler,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul]
  have e : Fintype.card Label = 16 := by decide
  rw [e]
  norm_num
  ring

theorem starStrict (δ μ x y : ℝ) (hδ : 0 < δ) (hμ : 4+16*δ < μ) (u v : Label → ℝ)
    (he : x ≤ y) (hu : ∀ i, u i ≤ y) (hv : ∀ i, x ≤ v i)
    (hne : ¬ (x = y ∧ ∀ i, u i = y ∧ x = v i)) :
    4*μ*(x-y) + ∑ i, sideWeight δ i * (u i - v i) < 0 := by
  apply star _ _ _ _ _ _ _ _ he hu hv hne
  · intro i
    rw [simpler]
    split <;> linarith
  · rw [sumLeaves]
    linarith

theorem rankForty (δ μ x y : ℝ) (hδ : 0 < δ) (hμ : 4+16*δ < μ) (u v : Label → ℝ)
    (he : x ≤ y) (hu : ∀ i, u i ≤ y) (hv : ∀ i, x ≤ v i)
    (hne : ¬ (x = y ∧ ∀ i, u i = y ∧ x = v i)) :
    (2*4 + 2*Fintype.card Label = 40) ∧
    (∀ b, ∑ i, Q i * Xc b i = 4 * Q b) ∧
    (∀ a b, 2 * (∑ i, Xc i a * Xc i b) = if a = b then (32:ℤ) else 0) ∧
    4*μ*(x-y) + ∑ i, sideWeight δ i * (u i - v i) < 0 :=
  ⟨by decide, walsh, joint, starStrict δ μ x y hδ hμ u v he hu hv hne⟩

end SlotCharge
