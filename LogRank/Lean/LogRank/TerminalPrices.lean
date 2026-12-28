module

public import LogRank.AnchorMask

/-! The final volume, radius and coefficient costs fit a single bit budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


set_option exponentiation.threshold 10000

theorem fixed_price (hb : 2 ≤ b) (hk : k.factorial ≤ b) :
    (k.factorial:ℝ) * (2 * (1 + ((b:ℝ)^10)^2)) ≤ 1 + (↑(b^1201):ℝ) := by
  have h₁ := b_one hb
  have h₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 1 + ((b:ℝ)^10)^2 ≤ (b:ℝ)^21 := by
    rw [← pow_mul]
    have h₀ := one_le_pow₀ (n := 20) h₁
    apply le_trans (show 1+(b:ℝ)^20 ≤ 2*(b:ℝ)^20 by linarith only [h₀])
    rw [show (21:ℕ) = 20+1 by decide,pow_succ' (b:ℝ) 20]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  rw [Nat.cast_pow]
  apply le_trans (mul_le_mul (by exact_mod_cast hk : (k.factorial:ℝ) ≤ b)
    (mul_le_mul h₂ hp (by positivity) (by positivity)) (by positivity) (by positivity))
  rw [← pow_succ',← pow_succ']
  exact (pow_le_pow_right₀ h₁ (by decide : 21+1+1 ≤ 1201)).trans
    (le_add_of_nonneg_left zero_le_one)

variable {g : X → Y → Bool}

theorem Represents.cheap {x : X} {y : Y} (h : Represents g z b 10 k x y)
    (e : Z ≃ V) (hb : 2 ≤ b) (hk : k.factorial ≤ b) :
    Angle.Cheap (b^1201) g (relabel e z) x y := by
  obtain ⟨f,_,he,hv⟩ := h
  let u := maskFor (Paths.signed g x y) f
  refine ⟨k+1,place (codeWord e k) (pay u),?_,?_,?_⟩
  · rw [← en,en_place]
    apply (pay_cost u).trans
    apply le_trans _ (fixed_price hb hk)
    exact mul_le_mul_of_nonneg_left ((mask_cost (sign_one g x y) f).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num))) (by positivity)
  · unfold u
    rw [exact_feature,mask_value (hv x),ite_eq_left rfl]
  intro i hi
  unfold u
  rw [exact_feature,mask_value (hv i),ite_eq_right hi]

end LogRank.Rounds
