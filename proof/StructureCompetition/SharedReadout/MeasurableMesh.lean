module

public import StructureCompetition.SharedReadout.Inflation

/-!
# A projective mesh with no continuity assumption on its cost

It suffices that the cost has continuous minorants with convergent
integrals. In particular this applies to the compact incidence model
without any tameness property of the set of subspaces.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set MeasureTheory Filter Topology
noncomputable section

variable {f g : ℝ → ℝ} {δ θ b : ℝ}

/-- One continuous minorant and one penalty parameter already give
a uniform estimate for every sufficiently large list. -/
theorem inflated_mesh (hδ : 0 < δ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hfg : ∀ t, g t ≤ f t) (hg : ∀ t, δ ≤ g t) (hf : ∀ t, f t ≤ 1)
    (hi : locallyIntegrableWeight f) (hc : Continuous g) :
    ∀ᶠ k : ℕ in atTop, ∃ c : Fin k → ℝ, (∀ i, c i ∈ Icc (0:ℝ) π) ∧
      ∀ t ∈ Icc (0:ℝ) π, ∃ i, f (c i) * |t-c i| ≤
        cellFactor θ * (mass (inflated f g δ θ) π / k) / 2 := by
  let q := inflated f g δ θ
  have hq : locallyIntegrableWeight q := inflated_integrable hi hc
  have hl : ∀ t, δ ≤ q t := fun t => (hg t).trans (inflated_ge hfg hδ t)
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.continuousOn : ContinuousOn g (Icc (0:ℝ) π))) (θ*δ) (mul_pos hθ hδ)
  have hm : Tendsto (fun k : ℕ => mass q π / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually (gt_mem_nhds (mul_pos hδ hd)),eventually_gt_atTop 0]
    with k hk hk'
  obtain ⟨x,y,hxy,hcov⟩ := mass_cells hq hδ hl hk'
  have sub (i) : Icc (x i) (y i) ⊆ Icc (0:ℝ) π :=
    Icc_subset_Icc (hxy i).1 (hxy i).2.2.1
  have hs (i) : y i - x i < d := by
    have hb := integral_constant_lower (hxy i).2.1 hq (fun t _ => hl t)
    rw [(hxy i).2.2.2] at hb
    exact lt_of_mul_lt_mul_left (hb.trans_lt hk) hδ.le
  have hv (i) (u : ℝ) (hu : u ∈ Icc (x i) (y i)) (v : ℝ) (hv' : v ∈ Icc (x i) (y i)) :
      g u ≤ g v + θ*δ := by
    have hx : dist u v < d := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hu.1,hu.2,hv'.1,hv'.2,hs i]
    have hg' := h u (sub i hu) v (sub i hv') hx
    rw [Real.dist_eq,abs_lt] at hg'
    linarith
  choose c hmem hgood using fun i =>
    cell_center hδ hθ hθ' hfg hg hf hq (hxy i).2.1 (hv i)
  refine ⟨c,fun i => sub i (hmem i),?_⟩
  intro t ht
  obtain ⟨i,hi'⟩ := hcov t ht
  have he := hgood i t hi'
  rw [(hxy i).2.2.2] at he
  exact ⟨i,he⟩

theorem select_inflation (f : ℝ → ℝ) (hb : mass f π / 2 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ cellFactor θ * mass f π / 2 < b := by
  have hc : Continuous (fun t => cellFactor t * mass f π / 2) := by
    unfold cellFactor
    fun_prop
  have h₀ : cellFactor 0 * mass f π / 2 < b := by simpa [cellFactor] using hb
  have h := (((hc.tendsto 0).eventually (gt_mem_nhds h₀)).and
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he,hl⟩ := (hp.and h).exists
  exact ⟨t,ht,hl.le,he⟩

theorem measurable_mesh {g : ℕ → ℝ → ℝ} (hδ : 0 < δ)
    (hi : locallyIntegrableWeight f) (hf : ∀ t, f t ≤ 1)
    (hc : ∀ n, Continuous (g n)) (hl : ∀ n t, δ ≤ g n t) (hfg : ∀ n t, g n t ≤ f t)
    (hm : Tendsto (fun n => mass (g n) π) atTop (𝓝 (mass f π)))
    (hb : mass f π / 2 < b) :
    ∀ᶠ k : ℕ in atTop, ∃ c : Fin k → ℝ, (∀ i, c i ∈ Icc (0:ℝ) π) ∧
      ∀ t ∈ Icc (0:ℝ) π, ∃ i, f (c i) * |t-c i| ≤ b / k := by
  obtain ⟨θ,hθ,hθ',he⟩ := select_inflation f hb
  have hg : Tendsto (fun n => mass (inflated f (g n) δ θ) π) atTop (𝓝 (mass f π)) := by
    have ht := hm.add ((tendsto_const_nhds (x := mass f π) |>.sub hm).const_mul (θ^2*δ)⁻¹)
    rw [sub_self,mul_zero,add_zero] at ht
    exact ht.congr fun n => (inflated_mass hi (hc n) δ θ).symm
  have ht := (hg.const_mul (cellFactor θ)).div_const 2
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  have h₁ := inflated_mesh hδ hθ hθ' (hfg n) (hl n) hf hi (hc n)
  filter_upwards [h₁,eventually_gt_atTop 0] with k hk hk'
  obtain ⟨c,hs,h⟩ := hk
  refine ⟨c,hs,?_⟩
  intro t hmem
  obtain ⟨i,hv⟩ := h t hmem
  refine ⟨i,hv.trans ?_⟩
  rw [← mul_div_assoc,div_right_comm]
  exact div_le_div_of_nonneg_right hn.le (Nat.cast_nonneg _)

end
end StructureCompetition.SharedReadout
