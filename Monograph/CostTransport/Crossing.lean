module

public import CostTransport.Wasserstein

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable {J : Set ℝ} {δ x y : ℝ}

def window (J : Set ℝ) (δ : ℝ) := Set.Icc (sSup J-δ) (sSup J+δ)

lemma threshold (h : IsLowerSet J) (hx : x ∈ J) (hy : y ∉ J) :
    x ≤ sSup J ∧ sSup J ≤ y := by
  have cap : ∀ z ∈ J, z ≤ y := fun z hz => le_of_not_gt (fun le => hy (h le.le hz))
  exact ⟨le_csSup ⟨y,cap⟩ hx,csSup_le ⟨x,hx⟩ cap⟩

lemma crossed (h : IsLowerSet J) (close : |y-x| < δ)
    (different : (x ∈ J ∧ y ∉ J) ∨ (y ∈ J ∧ x ∉ J)) : y ∈ window J δ := by
  have d := abs_lt.mp close
  rcases different with ⟨hx,hy⟩|⟨hy,hx⟩
  · have cut := threshold h hx hy
    exact ⟨by linarith only [cut,d],by linarith only [cut,d]⟩
  have cut := threshold h hy hx
  exact ⟨by linarith only [cut,d],by linarith only [cut,d]⟩

lemma crossing (h : IsLowerSet J) (pos : 0 < δ) (p : ℝ × ℝ) :
    |(Prod.fst ⁻¹' J).indicator (1 : ℝ × ℝ → ℝ) p -
      (Prod.snd ⁻¹' J).indicator (1 : ℝ × ℝ → ℝ) p| ≤
    (Prod.snd ⁻¹' window J δ).indicator (1 : ℝ × ℝ → ℝ) p + gap p/δ := by
  have rest : 0 ≤ gap p/δ := div_nonneg (abs_nonneg _) pos.le
  have nonneg : 0 ≤ (Prod.snd ⁻¹' window J δ).indicator (1 : ℝ × ℝ → ℝ) p :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have top (neq : (p.1 ∈ J ∧ p.2 ∉ J) ∨ (p.2 ∈ J ∧ p.1 ∉ J)) :
      1 ≤ (Prod.snd ⁻¹' window J δ).indicator (1 : ℝ × ℝ → ℝ) p + gap p/δ := by
    rcases lt_or_ge (gap p) δ with close|far
    · have hy : p ∈ Prod.snd ⁻¹' window J δ := crossed h close neq
      rw [Set.indicator_of_mem hy]
      exact le_add_of_nonneg_right rest
    exact le_add_of_nonneg_of_le nonneg ((one_le_div pos).mpr far)
  obtain ⟨x,y⟩ := p
  by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
  · simpa only [Set.indicator,Set.mem_preimage,hx,hy,ite_true,sub_self,abs_zero]
      using add_nonneg nonneg rest
  · have le := top (.inl ⟨hx,hy⟩)
    simpa [hx,hy,Set.indicator] using le
  · have le := top (.inr ⟨hy,hx⟩)
    simpa [hx,hy,Set.indicator] using le
  simpa [hx,hy,Set.indicator] using add_nonneg nonneg rest

end
end MultiplicationBudget.CostTransport
