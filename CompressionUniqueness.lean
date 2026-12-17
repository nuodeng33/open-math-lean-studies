module

public import CompressionSolutions
public import CompressionScale

@[expose] public section

/-! Close the paper's compressed positive scale existence and global
uniqueness for every sufficiently small positive compression parameter. -/
open Filter Topology Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

theorem normalized_compression_coordinates_tendsto {n : ℕ} (d : ℕ → Fin (n+1) → ℝ)
    (hd : ∀ k i, 0 < d k i)
    (h : Tendsto (fun k => ‖d k‖⁻¹ • d k) atTop (𝓝 (1 : Fin (n+1) → ℝ))) :
    Tendsto (fun k => normalizedCompressionWeight (d k)) atTop (𝓝 (1 : Fin n → ℝ)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hP (j : Fin (n+1)) : Tendsto (fun k => ‖d k‖⁻¹ * d k j) atTop (𝓝 1) :=
    (continuous_apply j).continuousAt.tendsto.comp h
  have hn (k : ℕ) : 0 < ‖d k‖ := norm_pos_iff.mpr (fun H => (hd k 0).ne' (congrFun H 0))
  have H := (hP i.succ).div (hP 0) one_ne_zero
  rw [div_self one_ne_zero] at H
  refine H.congr (fun k => ?_)
  change (‖d k‖⁻¹ * d k i.succ)/(‖d k‖⁻¹ * d k 0) = d k i.succ/d k 0
  field_simp [(hn k).ne',(hd k 0).ne']

theorem actual_compressed_positive_uniqueness {n : ℕ} (C : SeparatedOrdinary (n+1)) :
    ∃ g : ℝ → Fin n → ℝ, g 0 = 1 ∧ ContDiffAt ℝ ω g 0 ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        let d := reconstructCompressionWeight C.x (g δ,δ)
        ((∀ i, 0 < d i) ∧ (diagonal d*physicalK (compressedNodes C.x δ)).charpoly = (X-1)^(n+1)) ∧
        ∀ p : Fin (n+1) → ℝ, (∀ i, 0 < p i) →
          (diagonal p*physicalK (compressedNodes C.x δ)).charpoly = (X-1)^(n+1) → p = d := by
  obtain ⟨g,hg0,hg,hEq,hgraph⟩ := actual_compression_graph C.x C.increasing.injective
  refine ⟨g,hg0,hg,?_⟩
  have hC := (compressedNodes_positive C.x).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hgPos : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, 0 < g δ i := by
    rw [eventually_all]
    intro i
    have H := (continuous_apply i).continuousAt.tendsto.comp hg.continuousAt.tendsto
    rw [hg0] at H
    exact H.eventually (eventually_gt_nhds one_pos)
  have hUniq : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ p : Fin (n+1) → ℝ, (∀ i, 0 < p i) →
        (diagonal p*physicalK (compressedNodes C.x δ)).charpoly = (X-1)^(n+1) →
          p = reconstructCompressionWeight C.x (g δ,δ) := by
    by_contra H
    obtain ⟨δ,ht,hbad⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp H)
    simp only [not_forall] at hbad
    choose p hp hspec hneq using hbad
    have ht₀ := ht.mono_right nhdsWithin_le_nhds
    have hδ' := ht.eventually hδ
    have hn := compressed_normalized_limit C p δ ht₀ hδ' hp (Eventually.of_forall hspec)
    have hU := normalized_compression_coordinates_tendsto p hp hn
    have HH := (hU.prodMk_nhds ht₀).eventually hgraph
    have HC := ht.eventually hC
    have HAll : ∀ᶠ k : ℕ in atTop, p k = reconstructCompressionWeight C.x (g (δ k),δ k) := by
      filter_upwards [HH,HC,hδ'] with k Hk Hc Hd
      have hS := physical_solution_to_compression_system C.x (p k) (δ k) C.increasing.injective
        Hd (hp k) Hc (hspec k)
      have he := Hk.mp hS
      have hR := compressionWeight_reconstruction C.x (p k) (δ k) C.increasing.injective
        Hd (hp k) Hc (hspec k)
      rw [he] at hR
      exact hR
    obtain ⟨k,hk⟩ := HAll.exists
    exact hneq k hk
  filter_upwards [hC,hδ,hgPos.filter_mono nhdsWithin_le_nhds,
    hEq.filter_mono nhdsWithin_le_nhds,hUniq] with δ hc hd hgp he hu
  exact ⟨compression_system_to_physical_solution C.x (g δ,δ) C.increasing.injective hd hgp hc he,hu⟩

theorem physical_compression_exists_unique {n : ℕ} (C : SeparatedOrdinary (n+1)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃! d : Fin (n+1) → ℝ,
      (∀ i, 0 < d i) ∧ (diagonal d*physicalK (compressedNodes C.x δ)).charpoly = (X-1)^(n+1) := by
  obtain ⟨g,_,_,h⟩ := actual_compressed_positive_uniqueness C
  filter_upwards [h] with δ hd
  exact ⟨_,hd.1,fun _ hp => hd.2 _ hp.1 hp.2⟩

#print axioms IE28.physical_compression_exists_unique

end
end IE28
