module

public import LogRank.JointSelectMass

/-! Either the affordable sets realize the requested bit or one
selected density pays for the mismatch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.JointSelect

open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {m : ℕ}

theorem select {f : X → Y → Bool} (hf : Mixed f (2*m+6)) (t : Bool)
    {u a : X → ℝ} {v b : Y → ℝ} {z w : ℝ}
    (hu : ∀ x, 0 ≤ u x) (ha : ∀ x, 0 ≤ a x)
    (hv : ∀ y, 0 ≤ v y) (hb : ∀ y, 0 ≤ b y)
    (h₁ : ∑ x, u x = (Fintype.card X:ℝ)) (h₂ : ∑ y, v y = (Fintype.card Y:ℝ))
    (h₃ : ∑ x, u x * a x = (Fintype.card X:ℝ)*z)
    (h₄ : ∑ y, v y * b y = (Fintype.card Y:ℝ)*w) :
    ∃ x y, 0 < u x ∧ 0 < v y ∧ a x + b y ≤ 11/10*(z+w) ∧
      1/4096 ≤ u x*v y * (if f x y = t then (1:ℝ) else 1/4)^m := by
  have hx := good_mass hu ha h₁ h₃
  have hy := good_mass hv hb h₂ h₄
  have hp : ∃ x ∈ good u a z, ∃ y ∈ good v b w,
      f x y = t ∨ 4^m ≤ u x ∨ 4^m ≤ v y := by
    by_cases h : Fintype.card X ≤ 2^(2*m+6)*(good u a z).card
    · by_cases h' : Fintype.card Y ≤ 2^(2*m+6)*(good v b w).card
      · obtain ⟨x,hx',y,hy',he⟩ := hf _ _ h h' t
        exact ⟨x,hx',y,hy',Or.inl he⟩
      obtain ⟨y,hy',he⟩ := heavy hy (lt_of_not_ge h')
      obtain ⟨x,hx'⟩ := good_nonempty hx
      exact ⟨x,hx',y,hy',Or.inr (Or.inr he)⟩
    obtain ⟨x,hx',he⟩ := heavy hx (lt_of_not_ge h)
    obtain ⟨y,hy'⟩ := good_nonempty hy
    exact ⟨x,hx',y,hy',Or.inr (Or.inl he)⟩
  obtain ⟨x,hx',y,hy',he⟩ := hp
  obtain ⟨hx₀,hx₁⟩ := (mem_filter.mp hx').2
  obtain ⟨hy₀,hy₁⟩ := (mem_filter.mp hy').2
  refine ⟨x,y,by linarith only [hx₀],by linarith only [hy₀],
    by rw [mul_add]; exact add_le_add hx₁ hy₁,?_⟩
  split
  next =>
    rw [one_pow,mul_one]
    exact le_trans (by norm_num : (1:ℝ)/4096 ≤ 1/64*(1/64))
      (mul_le_mul hx₀ hy₀ (by norm_num) (hu x))
  next h =>
    rw [div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
    have h₀ : (1:ℝ)/4096 * 4^m ≤ 1/64 * 4^m :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    apply h₀.trans
    rcases he.resolve_left h with h₁|h₂
    · rw [mul_comm (1/64:ℝ)]
      exact mul_le_mul h₁ hy₀ (by norm_num) (hu x)
    exact mul_le_mul hx₀ h₂ (by positivity) (hu x)

end LogRank.JointSelect
