module

public import StructureCompetition.Spacing.Discrepancy

/-!
# Spacing theorem for all asymptotically optimal menus

The conclusion concerns the full sequence and the empirical CDF on
the entire real line. It does not require choosing exact minimizers.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

variable {P : Problem} {c₀ c : ℝ} {G : ℝ → ℝ → ℝ} {M : ℕ → Menu}

lemma Family.close_level (h : Family c₀ G) (hs : IsLevel c₀ G c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > c, 1 - total (G d) < δ := by
  have hc : Tendsto (fun d => total (G d)) (𝓝[>] c) (𝓝 (1:ℝ)) := by
    rw [← hs.2]
    exact (h.total_cont.continuousAt (isOpen_Ioi.mem_nhds hs.1)).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨d, hd, he⟩ := ((show ∀ᶠ d in 𝓝[>] c, c < d from self_mem_nhdsWithin).and
    (hc.eventually (lt_mem_nhds (by linarith : 1-δ < 1)))).exists
  exact ⟨d, hd, by change 1-δ < total (G d) at he; linarith⟩

namespace Assumptions

variable (h : Assumptions P c₀ G) (hs : IsLevel c₀ G c)
    (hm : ∀ᶠ N in atTop, P.Valid N (M N))
    (hv : Tendsto (fun N => P.value N (M N)) atTop (𝓝 c))
include h hs hm hv

theorem deviations {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, 0 < (M N).r ∧
      |((M N).r:ℝ) / P.k N - 1| < ε ∧
      ∀ x : ℝ, |(M N).empirical x - distribution (G c) x| < ε := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨d, hcd, he⟩ := h.family.close_level hs hδ
  have hd := hs.1.trans hcd
  have hg := h.family.positive hd
  filter_upwards [hm, hv.eventually (gt_mem_nhds hcd),
    eventually_massBound h.confined hg (h.law d hd) hδ,
    h.fine.grow.eventually_gt_atTop 0, h.fine.large δ hδ (1+δ),
    h.fine.large (total (G d)) hg.total_pos (1+δ)] with N hmN hvN hb hk hu hlarge
  have hbound := hb (M N) hmN (le_of_lt hvN)
  have hr : 0 < (M N).r := by
    by_contra! h'
    have hsum := hbound.whole
    rw [Nat.eq_zero_of_le_zero h', Nat.cast_zero, zero_add, one_mul] at hsum
    exact hlarge.not_ge hsum
  have h₁ : (1+δ) / (P.k N:ℝ) < δ :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < P.k N)).mpr (by linarith)
  have h₂ : 1-total (G d)+δ+(1+δ)/(P.k N:ℝ) < ε := by
    have : 4*δ = ε := by unfold δ; ring
    linarith
  exact ⟨hr, (hbound.ratio_error hδ.le hmN.2.1 hk).trans_lt h₂,
    fun x => (hbound.empirical_error h.family hs hcd hδ.le hr hmN.2.1 x).trans_lt h₂⟩

theorem count_tendsto :
    Tendsto (fun N => ((M N).r : ℝ) / P.k N) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.deviations hs hm hv hε] with N hN
  rw [Real.dist_eq]
  exact hN.2.1

theorem empirical_tendsto :
    TendstoUniformly (fun N => (M N).empirical) (distribution (G c)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h.deviations hs hm hv hε] with N hN x
  rw [Real.dist_eq, abs_sub_comm]
  exact hN.2.2 x

end Assumptions

/-- SPACING. The optimal level is unique, the finite grid minima exist
eventually and converge to it, and all menus approaching it exhaust the
budget asymptotically and have the asserted uniform empirical law. -/
theorem spacing (h : Assumptions P c₀ G) :
    ∃ c : ℝ, IsLevel c₀ G c ∧ (∀ d, IsLevel c₀ G d → d = c) ∧
      (∃ A : ℕ → Menu, ∀ᶠ N in atTop, P.Valid N (A N) ∧ P.value N (A N) = P.optimum N) ∧
      Tendsto P.optimum atTop (𝓝 c) ∧
      ∀ M : ℕ → Menu, (∀ᶠ N in atTop, P.Valid N (M N)) →
        Tendsto (fun N => P.value N (M N)) atTop (𝓝 c) →
          Tendsto (fun N => ((M N).r:ℝ) / P.k N) atTop (𝓝 1) ∧
          TendstoUniformly (fun N => (M N).empirical) (distribution (G c)) atTop := by
  obtain ⟨c, hs, hu⟩ := h.exists_unique_level
  exact ⟨c, hs, hu, h.optimal_sequence, h.optimum_tendsto hs, fun _ hm hv =>
    ⟨h.count_tendsto hs hm hv, h.empirical_tendsto hs hm hv⟩⟩

end StructureCompetition.Spacing
