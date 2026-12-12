import Mathlib.Topology.Instances.Real.Lemmas

/-!
# O4 threshold transfer

Use the same positive slack for the cap and the objective. The cap is
clipped to one when evaluating the profile, so no regularity of an extension
outside the physical interval is required. Right continuity is local at h.
-/

open Filter Set
open scoped Topology

namespace MAIS.O4Threshold

variable {P : ℝ → ℝ} {h y : ℝ}

/-- A weak profile test is exactly the germ of the strict perturbed test. -/
theorem weak_iff_eventually_strict (hh : h ∈ Icc (0 : ℝ) 1)
    (hmono : AntitoneOn P (Icc 0 1)) (hright : ContinuousWithinAt P (Icc h 1) h) :
    P h ≤ y ↔ ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (min (h + δ) 1) < y + δ := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hcap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), min (h + δ) 1 ∈ Icc h 1 :=
    hpos.mono fun δ hd => ⟨le_min (le_add_of_nonneg_right hd.le) hh.2, min_le_right _ _⟩
  constructor
  · intro hy
    exact (hpos.and hcap).mono fun δ ⟨hd, hc⟩ =>
      ((hmono hh ⟨hh.1.trans hc.1, hc.2⟩ hc.1).trans hy).trans_lt
        (lt_add_of_pos_right y hd)
  · intro ht
    have shift (a : ℝ) : Tendsto (fun δ => a + δ) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := a)).add hid
    have hc : Tendsto (fun δ => min (h + δ) 1) (𝓝[>] (0 : ℝ)) (𝓝[Icc h 1] h) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hcap⟩
      simpa only [min_eq_left hh.2] using (shift h).min (tendsto_const_nhds (x := (1 : ℝ)))
    exact le_of_tendsto_of_tendsto (hright.tendsto.comp hc) (shift y)
      (ht.mono fun _ hlt => hlt.le)

variable {X : Type*} {K : Set X} {cap loss : X → ℝ}

/-- An infimum over capped feasible points. No attainment assumption. -/
def Profile (K : Set X) (cap loss : X → ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, IsGLB (loss '' {x ∈ K | cap x ≤ t}) (P t)

theorem Profile.antitone (hp : Profile K cap loss P) : AntitoneOn P (Icc 0 1) := by
  intro a ha b hb hab
  exact (hp a ha).mono (hp b hb) (image_mono fun _ hx => ⟨hx.1, hx.2.trans hab⟩)

/-- Strict witnesses can come from a different feasible point for each slack.
The forward direction approximates the infimum at the original cap. -/
theorem weak_iff_eventually_witness (hh : h ∈ Icc (0 : ℝ) 1)
    (hp : Profile K cap loss P) (hbound : ∀ x ∈ K, cap x ≤ 1)
    (hright : ContinuousWithinAt P (Icc h 1) h) :
    P h ≤ y ↔ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ K, cap x < h + δ ∧ loss x < y + δ := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  constructor
  · intro hy
    refine hpos.mono fun δ hd => ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, _, hxlt⟩ :=
      (hp h hh).exists_between (hy.trans_lt (lt_add_of_pos_right y hd))
    exact ⟨x, hx.1, hx.2.trans_lt (lt_add_of_pos_right h hd), hxlt⟩
  · intro ht
    apply (weak_iff_eventually_strict hh hp.antitone hright).mpr
    refine (hpos.and ht).mono fun δ hd => ?_
    obtain ⟨hd, x, hx, hxc, hxl⟩ := hd
    have hm : min (h + δ) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hh.1 hd.le) zero_le_one, min_le_right _ _⟩
    exact ((hp _ hm).1 ⟨x, ⟨hx, le_min hxc.le (hbound x hx)⟩, rfl⟩).trans_lt hxl

/-- Equality to the uncapped optimum, including the endpoint h = 1. -/
theorem optimal_iff_eventually_witness (hh : h ∈ Icc (0 : ℝ) 1)
    (hp : Profile K cap loss P) (hbound : ∀ x ∈ K, cap x ≤ 1)
    (hright : ContinuousWithinAt P (Icc h 1) h) :
    P h = P 1 ↔ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ K, cap x < h + δ ∧ loss x < P 1 + δ := by
  rw [← weak_iff_eventually_witness hh hp hbound hright]
  exact ⟨fun he => he.le, fun hl => le_antisymm hl (hp.antitone hh ⟨zero_le_one, le_rfl⟩ hh.2)⟩

/-- On a compact search space (for example a compact subtype), closed
cap constraints and a continuous loss suffice to recover an actual witness.
The cap itself need not be continuous at degenerate parameters. -/
theorem compact_witness_iff_eventually_strict [TopologicalSpace X] [CompactSpace X]
    (hc : IsClosed {p : ℝ × X | cap p.2 ≤ p.1}) (hl : Continuous loss) :
    (∃ x, cap x ≤ h ∧ loss x ≤ y) ↔
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x, cap x < h + δ ∧ loss x < y + δ := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  constructor
  · rintro ⟨x, hx, hy⟩
    exact hpos.mono fun δ hd =>
      ⟨x, hx.trans_lt (lt_add_of_pos_right h hd), hy.trans_lt (lt_add_of_pos_right y hd)⟩
  · intro ht
    let S := {p : ℝ × X | cap p.2 ≤ h + p.1 ∧ loss p.2 ≤ y + p.1}
    have hs : IsClosed S := by
      have hf : Continuous (fun p : ℝ × X => (h + p.1, p.2)) :=
        (continuous_const.add continuous_fst).prodMk continuous_snd
      exact (hc.preimage hf).inter
        (isClosed_le (hl.comp continuous_snd) (continuous_const.add continuous_fst))
    have h0 : (0 : ℝ) ∈ Prod.fst '' S := by
      refine (isClosedMap_fst_of_compactSpace S hs).mem_of_tendsto
        (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds) ?_
      exact ht.mono fun δ ⟨x, hx, hy⟩ => ⟨(δ, x), ⟨hx.le, hy.le⟩, rfl⟩
    obtain ⟨⟨δ, x⟩, hx, hd⟩ := h0
    change δ = 0 at hd
    subst δ
    exact ⟨x, by simpa [S] using hx⟩

/-- Simultaneous strict perturbation on a compact chart. This applies to
finite families of polynomial residuals, and even to arbitrary intersections
of continuous constraints. Only continuity on the chart is needed. -/
theorem compact_residuals_iff_eventually_strict [TopologicalSpace X] {ι : Type*}
    (hK : IsCompact K) {g : ι → X → ℝ} (hg : ∀ i, ContinuousOn (g i) K)
    (hl : ContinuousOn loss K) :
    (∃ x ∈ K, (∀ i, 0 ≤ g i x) ∧ loss x ≤ y) ↔
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ K, (∀ i, -δ < g i x) ∧ loss x < y + δ := by
  constructor
  · rintro ⟨x, hx, hgx, hy⟩
    have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    exact hpos.mono fun δ hd =>
      ⟨x, hx, fun i => (neg_neg_of_pos hd).trans_le (hgx i),
        hy.trans_lt (lt_add_of_pos_right y hd)⟩
  · intro ht
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let S := {p : ℝ × K | (∀ i, -p.1 ≤ g i p.2) ∧ loss p.2 ≤ y + p.1}
    have hs : IsClosed S := by
      have hc : IsClosed {p : ℝ × K | ∀ i, -p.1 ≤ g i p.2} := by
        rw [setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_fst.neg
          ((continuousOn_iff_continuous_restrict.mp (hg i)).comp continuous_snd)
      exact hc.inter (isClosed_le
        ((continuousOn_iff_continuous_restrict.mp hl).comp continuous_snd)
        (continuous_const.add continuous_fst))
    have h0 : (0 : ℝ) ∈ Prod.fst '' S := by
      refine (isClosedMap_fst_of_compactSpace S hs).mem_of_tendsto
        (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds) ?_
      exact ht.mono fun δ ⟨x, hx, hgx, hy⟩ =>
        ⟨(δ, ⟨x, hx⟩), ⟨fun i => (hgx i).le, hy.le⟩, rfl⟩
    obtain ⟨⟨δ, x⟩, hx, hd⟩ := h0
    change δ = 0 at hd
    subst δ
    exact ⟨x, x.property, by simpa [S] using hx⟩

/-- Squared Gram cap on an arbitrary finite list of column pairs. Zero
columns cause no division and require no separate nonvanishing premise. -/
theorem gram_residuals_iff_eventually_strict [TopologicalSpace X] {ι : Type*}
    {a b c : ι → X → ℝ} (hK : IsCompact K)
    (ha : ∀ i, ContinuousOn (a i) K) (hb : ∀ i, ContinuousOn (b i) K)
    (hc : ∀ i, ContinuousOn (c i) K) (hl : ContinuousOn loss K) :
    (∃ x ∈ K, (∀ i, 0 ≤ h * a i x * b i x - c i x ^ 2) ∧ loss x ≤ y) ↔
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ K,
        (∀ i, -δ < h * a i x * b i x - c i x ^ 2) ∧ loss x < y + δ :=
  compact_residuals_iff_eventually_strict
    (g := fun i x => h * a i x * b i x - c i x ^ 2) hK
    (fun i => ((continuousOn_const.mul (ha i)).mul (hb i)).sub ((hc i).pow 2)) hl

#print axioms compact_residuals_iff_eventually_strict
#print axioms gram_residuals_iff_eventually_strict
#print axioms compact_witness_iff_eventually_strict
#print axioms weak_iff_eventually_strict
#print axioms Profile.antitone
#print axioms weak_iff_eventually_witness
#print axioms optimal_iff_eventually_witness

end MAIS.O4Threshold
