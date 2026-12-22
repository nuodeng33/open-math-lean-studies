module

public import StructureCompetition.CubicTransition.FixedRound

/-!
# Fixed-height witnesses along arbitrary subsequences

Rounding is performed on the mesh k/n of the chosen subsequence.
No regularity of the selected menu positions is assumed.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing

variable {d k φ : ℕ → ℕ} {t ζ X G c : ℝ} {x y : ℕ → ℝ} {s : Role}

lemma fixed_sizes (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) (hφ : StrictMono φ) :
    (∀ᶠ i in atTop, 0 < d (φ i)) ∧ (∀ᶠ i in atTop, 0 < k (φ i)) ∧
    Tendsto (fun i => (k (φ i):ℝ)) atTop atTop ∧
    Tendsto (fun i => (k (φ i):ℝ)/d (φ i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, 0 < (k (φ i):ℝ)/d (φ i) := by
  have hd' := hφ.tendsto_atTop.eventually hd
  have hk' := hk.comp hφ.tendsto_atTop
  have hkp : ∀ᶠ i in atTop, 0 < k (φ i) := hk'.eventually_gt_atTop 0
  refine ⟨hd',hkp,tendsto_natCast_atTop_atTop.comp hk',hkd.comp hφ.tendsto_atTop,?_⟩
  filter_upwards [hd',hkp] with i hi hi'
  positivity

theorem fixed_long_gap_law (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    LongGapLaw (fixedProblem d k t ζ) := by
  intro s φ hφ x y he hG
  change Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop atTop at hG
  obtain ⟨hd',hkp,_,hδ,hδp⟩ := fixed_sizes hd hk hkd hφ
  refine tendsto_atTop.2 fun a => ?_
  let c := max a 0 + 1
  have hc : 0 < c := by unfold c; linarith [le_max_right a 0]
  have hac : a ≤ c := by unfold c; linarith [le_max_left a 0]
  let U := c / fixedCap t ζ + 1
  have hu : 0 < U := add_pos (div_pos hc (fixedCap_pos t hζ)) zero_lt_one
  obtain ⟨hr,hrp⟩ := fixed_round hu hδ hδp
  have hl := hr.eventually_const_lt (show c / fixedCap t ζ < U from lt_add_one _)
  have hb := (hr.add hr).eventually_lt_const (lt_add_one (U+U))
  filter_upwards [hd',hkp,hrp,hl,hb,hG.eventually_ge_atTop (U+U+1)]
    with i hi hi' hp hl' hb' hg
  exact hac.trans (fixed_balanced_bound ht hζ hi hi' (he i).1 (he i).2 hc hp rfl
    (hb'.le.trans hg) hl')

/-- Every strictly smaller positive target is eventually attained by
the exact finite edge problem, including in the limits X=0 and X=1. -/
theorem fixed_eventually_above (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) (hφ : StrictMono φ)
    (he : ∀ i, (fixedProblem d k t ζ).Edge (φ i) s (x i) (y i) ∧ x i < y i)
    (hX : X ∈ Icc (0:ℝ) 1) (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 X))
    (hG : Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop (𝓝 G))
    (hc : 0 < c) (hlt : c < G * fixedH t ζ X) :
    ∀ᶠ i in atTop, c ≤ (fixedProblem d k t ζ).cost (φ i) s (x i) (y i) := by
  obtain ⟨U,V,hU,hV,hs,hm⟩ := fixed_spare_split ht hζ hX hc hlt
  obtain ⟨hd',hkp,hk',hδ,hδp⟩ := fixed_sizes hd hk hkd hφ
  obtain ⟨hu,hup⟩ := fixed_round hU hδ hδp
  obtain ⟨hv,hvp⟩ := fixed_round hV hδ hδp
  have hlen := (hu.add hv).eventually_lt hG hs
  have hleft := (hx.add (hu.div_atTop hk')).mul (fixed_term_limit ht hU hu ζ c)
  have hright := ((hy.const_sub 1).add (hv.div_atTop hk')).mul (fixed_term_limit ht hV hv ζ c)
  have hmass := hleft.add hright
  rw [add_zero,add_zero] at hmass
  filter_upwards [hd',hkp,hup,hvp,hlen,hmass.eventually_lt_const hm] with i hi hi' hp hp' hw hm'
  exact fixed_pair_bound ht hζ.1 hi hi' (he i).1 (he i).2 hc hp hp' rfl rfl hw.le hm'.le

end StructureCompetition.CubicTransition
