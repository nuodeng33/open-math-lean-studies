import LetterDual

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

/-- Optimal universal upper factor from the first Gram comparison only. -/
theorem gram_upper {z : X → Z → ℝ} (hs : step z δ) (hδ : 0 < δ)
    {p : Key Z d → ℝ} (hp : p (Jet.empty _ _) = 0)
    (hk : k ≤ d) (hd : d ≤ n) (hpdeg : DegreeLE p k)
    (ha : 0 < a) (hab : a ≤ b) (hn : 0 < n) :
    ∃ g : Key Z n → ℝ,
      (∀ i, Jet.eval (b • z i) ⬝ᵥ g = Jet.eval (a • z i) ⬝ᵥ p) ∧
      en g ≤ powers (a*δ) k / powers (b*δ) n * en p := by
  have hb := ha.trans_le hab
  have hden := powers_pos (mul_pos hb hδ) hn
  obtain ⟨g,c,hfit,hg,he⟩ := fit_span z hp hd hpdeg a b hb.ne'
  refine ⟨g,hfit,?_⟩
  have hprice : en (joinRows z c d k a) ≤ powers (a*δ) k / powers (b*δ) n * en g := by
    rw [hg, join_en z c hk, join_en z c le_rfl, div_mul_eq_mul_div]
    exact (le_div_iff₀ hden).mpr (ratio hs c ha.le hab (hk.trans hd))
  rcases (en_nn g).eq_or_lt with hz | hz
  · have hpa : 0 ≤ powers (a*δ) k := sum_nonneg fun i _ => sq_nonneg _
    rw [← hz]
    exact mul_nonneg (div_nonneg hpa hden.le) (en_nn p)
  apply le_of_mul_le_mul_right _ hz
  calc
    en g * en g = (joinRows z c d k a ⬝ᵥ p)^2 := by rw [he,sq]
    _ ≤ en (joinRows z c d k a) * en p := Angle.cs _ _
    _ ≤ powers (a*δ) k / powers (b*δ) n * en g * en p :=
      mul_le_mul_of_nonneg_right hprice (en_nn p)
    _ = _ := by ring

theorem alphabet_upper {z : X → Z → ℝ} (hs : binary z δ) (hδ : 0 < δ)
    {p : Key Z d → ℝ} (hp : p (Jet.empty _ _) = 0) (hu : en p ≤ 1)
    (hk : k ≤ d) (hpdeg : DegreeLE p k)
    (ha : 0 < a) (hab : a ≤ b) (h : 0 < k) :
    ∃ g : Key Z (d+d) → ℝ,
      (∀ i, Jet.eval (b • z i) ⬝ᵥ g = Jet.eval (a • z i) ⬝ᵥ p) ∧
      en g ≤ powers (a*δ) k / powers (b*δ) (d+d) := by
  obtain ⟨g,hg,he⟩ := gram_upper (binary_step hs hδ.le) hδ hp hk
    (Nat.le_add_right d d) hpdeg ha hab (by omega)
  have hpos := div_pos (powers_pos (mul_pos ha hδ) h)
      (powers_pos (mul_pos (ha.trans_le hab) hδ) (by omega : 0 < d+d))
  exact ⟨g,hg,he.trans (mul_le_of_le_one_right hpos.le hu)⟩

end LetterCost
end
