module

public import PairPrefix.CenterMap
public import PairPrefix.CenterPair

/-! PAIR-CHARTS. Equivalence of the ordinary and normalized closures at a centered monic target. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

def normalized (m n : ℕ) (R : ℝ[X] → ℝ[X] → Prop) : Set (Coeff m × Coeff n) :=
  {z | ∃ G D : ℝ[X], Head m G ∧ Head n D ∧ R G D ∧ z = (vec m G,vec n D)}

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

variable {R : ℝ[X] → ℝ[X] → Prop}

lemma normalize_lim {l : ℕ → Coeff n} (hd : Head n F) (hl : Tendsto l atTop (𝓝 (vec n F))) :
    Tendsto (normalizeVec n ∘ l) atTop (𝓝 (vec n F)) ∧
    ∀ᶠ i in atTop, l i (Fin.last n) ≠ 0 := by
  have hn := (normalize_at hd).tendsto.comp hl
  rw [vector_fixed hd] at hn
  exact ⟨hn,(tendsto_pi_nhds.mp hl (Fin.last n)).eventually_ne
    (by change F.coeff n ≠ 0;rw [hd.top];exact one_ne_zero)⟩

theorem normalized_mem (h : Supports m n R) (hm : 0 < m) (hn : 0 < n)
    (hg : Head m G) (hd : Head n D)
    (he : (vec m G,vec n D) ∈ closure (joint m n R)) :
    (vec m G,vec n D) ∈ closure (normalized m n R) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp he
  obtain ⟨h₁,l₁⟩ := normalize_lim (l := Prod.fst ∘ z) hg
    (continuous_fst.continuousAt.tendsto.comp ht)
  obtain ⟨h₂,l₂⟩ := normalize_lim (l := Prod.snd ∘ z) hd
    (continuous_snd.continuousAt.tendsto.comp ht)
  apply mem_closure_of_tendsto (h₁.prodMk_nhds h₂)
  filter_upwards [l₁,l₂] with i t₁ t₂
  obtain ⟨F,H,hh,ef,eh,eq⟩ := hz i
  simp only [Function.comp_apply,eq] at t₁ t₂ ⊢
  rw [normalize_get ef,normalize_get eh]
  exact ⟨normal m F,normal n H,normal_head hm ef t₁,normal_head hn eh t₂,h F H hh ef eh t₁ t₂,rfl⟩

theorem normalization_iff (h : Supports m n R) (hm : 0 < m) (hn : 0 < n)
    (hg : Head m G) (hd : Head n D) :
    (vec m G,vec n D) ∈ closure (joint m n R) ↔
    (vec m G,vec n D) ∈ closure (normalized m n R) := by
  refine ⟨normalized_mem h hm hn hg hd,fun he => closure_mono (show normalized m n R ⊆ joint m n R from ?_) he⟩
  rintro z ⟨F,H,hf,hh,mem,rfl⟩
  exact ⟨F,H,mem,hf.degree.le,hh.degree.le,rfl⟩

end
end MultiplicationBudget.PairPrefix
