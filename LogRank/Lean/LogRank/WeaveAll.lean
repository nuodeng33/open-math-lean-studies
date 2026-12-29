module

public import LogRank.WeaveDilate

/-! One pair of Gram matrices works at all pairs of degrees. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}

variable {F : X → Y → ℝ} {Γ L : ℝ}

theorem threshold (m n : ℕ) (hl : 2 * √((m+1:ℝ)*(n+1:ℝ)) ≤ L) :
    size m n L⁻¹ ≤ 1/4 := by
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  rw [size,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  linarith only [he]

theorem UnitPair.any (hc : UnitPair a b₀ Γ⁻¹) (hg : 0 < Γ)
    (hf : ∀ i y, a i ⬝ᵥ b₀ y = F i y / Γ) (m n : ℕ) :
    PairBlock.Lift F (power a m) (power b₀ n) (max 4 (2*base m n Γ)) := by
  let B := √((m+1:ℝ)*(n+1:ℝ))
  have hp : 0 < B := by unfold B; positivity
  let L := max Γ (2*B)
  have hl : Γ ≤ L := le_max_left ..
  have hL := hg.trans_le hl
  obtain ⟨u,v,hu,hv,he⟩ := dilate a b₀ hg hl
  have hu' : ∀ i y, u i ⬝ᵥ v y = F i y / L := by
    intro i y
    rw [he,hf]
    field_simp
  have hc' : UnitPair u v L⁻¹ := by
    refine ⟨fun i => (hu i i).trans (hc.left i),fun y => (hv y y).trans (hc.right y),?_⟩
    intro i y
    rw [he,mul_pow,hc.cross]
    field_simp
  have ht := threshold m n (show 2*B ≤ L from le_max_right ..)
  apply raise_cost (remask (hc'.low hL hu' ht) hu hv)
  calc
    _ ≤ base m n L * 2 := mul_le_mul_of_nonneg_left (by linarith only [ht])
      (show 0 ≤ L/B from (div_pos hL hp).le)
    _ ≤ _ := by
      change L/B*2 ≤ max 4 (2*(Γ/B))
      by_cases h : Γ ≤ 2*B
      · rw [show L = 2*B from max_eq_right h,mul_div_cancel_right₀ _ hp.ne']
        exact le_trans (by norm_num : (2:ℝ)*2 ≤ 4) (le_max_left ..)
      rw [show L = Γ from max_eq_left (le_of_not_ge h),mul_comm]
      exact le_max_right ..

end LogRank.Weave
