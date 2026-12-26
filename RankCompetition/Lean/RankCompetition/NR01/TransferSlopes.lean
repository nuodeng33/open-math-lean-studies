module

public import RankCompetition.NR01.TransferInteraction

/-! The slope relative to a fixed point of a circle determines
every other point. The mixed difference on a rectangle factors
as a product of two slope differences. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.NR01.Transfer.Quadratic

lemma slope_rule {a b : ℝ} (h : 2*a-a^2-b^2 = 0) (ha : a ≠ 0) :
    (1 + (b/a)^2)*a = 2 := by
  field_simp
  linarith

lemma slope_inj {a b c d : ℝ}
    (h₁ : 2*a-a^2-b^2 = 0) (h₂ : 2*c-c^2-d^2 = 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (he : b/a = d/c) : (a,b) = (c,d) := by
  have hh := slope_rule h₁ ha
  rw [he] at hh
  have hs : a = c := mul_left_cancel₀ (by positivity : 1+(d/c)^2 ≠ 0)
    (hh.trans (slope_rule h₂ hc).symm)
  subst c
  have ht := congrArg (fun t => t * a) he
  rw [div_mul_cancel₀ _ ha,div_mul_cancel₀ _ ha] at ht
  exact Prod.ext rfl ht

lemma slope_diff {a b c d : ℝ}
    (h₁ : 2*a-a^2-b^2 = 0) (h₂ : 2*c-c^2-d^2 = 0)
    (ha : (a,b) ≠ (0,0)) (hc : (c,d) ≠ (0,0)) (hd : (a,b) ≠ (c,d)) :
    a ≠ 0 ∧ c ≠ 0 ∧ b/a ≠ d/c := by
  have hu (x y : ℝ) (h : 2*x-x^2-y^2 = 0) (hne : (x,y) ≠ (0,0)) : x ≠ 0 := by
    rintro rfl
    exact hne (Prod.ext rfl (sq_eq_zero_iff.mp (by linarith)))
  have h₃ := hu a b h₁ ha
  have h₄ := hu c d h₂ hc
  exact ⟨h₃,h₄,fun he => hd (slope_inj h₁ h₂ h₃ h₄ he)⟩

variable {I : Type*} {a b : I → ℝ} {c : I → I → ℝ}

lemma slope_split {i j} (hi : a i ≠ 0) (hj : a j ≠ 0) (h : interaction a b c i j = 0) :
    c i j / a j + c j i / a i = 1 + (b i / a i) * (b j / a j) := by
  unfold interaction at h
  field_simp
  linarith

theorem slope_rectangle {i j k l}
    (hr : ∀ t, c i t = c k t) (hs : ∀ t, c j t = c l t)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hk : a k ≠ 0) (hl : a l ≠ 0)
    (hij : interaction a b c i j = 0) (hil : interaction a b c i l = 0)
    (hkj : interaction a b c k j = 0) (hkl : interaction a b c k l = 0) :
    b i / a i = b k / a k ∨ b j / a j = b l / a l := by
  have h₁ := slope_split hi hj hij
  have h₂ := slope_split hi hl hil
  have h₃ := slope_split hk hj hkj
  have h₄ := slope_split hk hl hkl
  rw [hr,hs] at h₁
  rw [hr] at h₂
  rw [hs] at h₃
  have he : (b i / a i - b k / a k) * (b j / a j - b l / a l) = 0 := by
    linear_combination -h₁ + h₂ + h₃ - h₄
  simpa only [mul_eq_zero,sub_eq_zero] using he

end RankCompetition.NR01.Transfer.Quadratic
