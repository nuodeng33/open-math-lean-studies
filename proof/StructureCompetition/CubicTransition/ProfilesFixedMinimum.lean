module

public import StructureCompetition.CubicTransition.ProfilesFixedBounds

/-!
# Attainment and uniqueness for a fixed positive fold height

A positive-height feasible split satisfies x h ≤ s and
(1-x) h ≤ 1-s. Both inequalities pass to limits. Thus a compact
subsequence stays inside the open split interval at an interior weight.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t ζ x h s : ℝ}

theorem fixedFeasible_limit (ht : 1 ≤ t) (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 < h)
    {Z X H : ℕ → ℝ} (hz : Tendsto Z atTop (𝓝 ζ)) (hx' : Tendsto X atTop (𝓝 x))
    (hh' : Tendsto H atTop (𝓝 h)) (hZ : ∀ i, 0 ≤ Z i)
    (hX : ∀ i, X i ∈ Icc (0:ℝ) 1)
    (hF : ∀ i, H i ∈ fixedFeasible t (Z i) (X i)) : h ∈ fixedFeasible t ζ x := by
  choose S hs hle using fun i => (hF i).2
  have hb i := fixed_split_bounds ht (hZ i) (hX i) (hF i).1 (hs i) (hle i)
  obtain ⟨s, _, φ, hφ, hs'⟩ := isCompact_Icc.tendsto_subseq
    (x := S) (fun i => Ioo_subset_Icc_self (hs i))
  have hm := hφ.tendsto_atTop
  have h₁ : x*h ≤ s := le_of_tendsto_of_tendsto' ((hx'.mul hh').comp hm) hs'
    (fun i => (hb (φ i)).1)
  have h₂ : (1-x)*h ≤ 1-s := le_of_tendsto_of_tendsto' (((hx'.const_sub 1).mul hh').comp hm)
    (hs'.const_sub 1) (fun i => (hb (φ i)).2)
  have hpos : s ∈ Ioo (0:ℝ) 1 := ⟨(mul_pos hx.1 hh).trans_le h₁,
    sub_pos.mp ((mul_pos (sub_pos.mpr hx.2) hh).trans_le h₂)⟩
  have hf := tendsto_fixedObjective ht hpos (hz.comp hm) (hx'.comp hm) (hh'.comp hm) hs'
  exact ⟨hh.le, s, hpos, le_of_tendsto' hf fun i => hle (φ i)⟩

lemma fixedFeasible_eventually_not {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ht : 1 ≤ t) (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 < h)
    {Z X H : ι → ℝ} (hz : Tendsto Z l (𝓝 ζ)) (hx' : Tendsto X l (𝓝 x))
    (hh' : Tendsto H l (𝓝 h)) (hZ : ∀ᶠ i in l, 0 ≤ Z i)
    (hX : ∀ᶠ i in l, X i ∈ Icc (0:ℝ) 1) (hF : h ∉ fixedFeasible t ζ x) :
    ∀ᶠ i in l, H i ∉ fixedFeasible t (Z i) (X i) := by
  by_contra hbad
  have hf : ∃ᶠ i in l, H i ∈ fixedFeasible t (Z i) (X i) := hbad
  obtain ⟨φ, hφ, hp⟩ := exists_seq_forall_of_frequently (hf.and_eventually (hZ.and hX))
  exact hF (fixedFeasible_limit ht hx hh (hz.comp hφ) (hx'.comp hφ) (hh'.comp hφ)
    (fun i => (hp i).2.1) (fun i => (hp i).2.2) (fun i => (hp i).1))

lemma fixedH_attained (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) : fixedH t ζ x ∈ fixedFeasible t ζ x := by
  let h := fixedH t ζ x
  have hx' := Ioo_subset_Icc_self hx
  have hp := fixedH_pos ht hζ hx'
  by_contra hbad
  have hev := fixedFeasible_eventually_not ht hx hp tendsto_const_nhds tendsto_const_nhds
    (show Tendsto (fun y : ℝ => y) (𝓝[<] h) (𝓝 h) from tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ => hζ.1) (Eventually.of_forall fun _ => hx') hbad
  have he : ∀ᶠ u in 𝓝[<] h, 0 < u := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)
  obtain ⟨u, hu, hu', hf⟩ := ((show ∀ᶠ u in 𝓝[<] h, u < h from self_mem_nhdsWithin).and
    (he.and hev)).exists
  obtain ⟨s, hs, hh⟩ := fixedH_slack ht hζ hx' hu'.le hu
  exact hf ⟨hu'.le, s, hs, hh.le⟩

theorem fixedH_minimum (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    IsLeast (fixedObjective t ζ x (fixedH t ζ x) '' Ioo (0:ℝ) 1) 1 := by
  obtain ⟨_, s, hs, hle⟩ := fixedH_attained ht hζ hx
  have h (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) := fixedH_min_le ht hζ (Ioo_subset_Icc_self hx) hu
  exact ⟨⟨s, hs, le_antisymm hle (h _ hs)⟩, by rintro _ ⟨u, hu, rfl⟩; exact h _ hu⟩

theorem fixedH_unique (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h) :
    IsLeast (fixedObjective t ζ x h '' Ioo (0:ℝ) 1) 1 ↔ h = fixedH t ζ x := by
  constructor
  · intro hmin
    obtain ⟨s, hs, he⟩ := hmin.1
    have hx' := Ioo_subset_Icc_self hx
    refine le_antisymm (fixedH_ge_of_feasible ht hζ hx' ⟨hh, s, hs, he.le⟩) ?_
    by_contra! hlt
    obtain ⟨u, hu, he⟩ := fixedH_slack ht hζ hx' hh hlt
    exact he.not_ge (hmin.2 ⟨u, hu, rfl⟩)
  · rintro rfl
    exact fixedH_minimum ht hζ hx

end StructureCompetition.CubicTransition
