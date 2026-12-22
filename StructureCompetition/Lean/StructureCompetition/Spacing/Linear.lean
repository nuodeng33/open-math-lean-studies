module

public import StructureCompetition.Spacing.Confinement

/-!
# Interfaces for pointwise growth and linear edge limits

Strict pointwise growth supplies strict decrease of the integral.
For L(v,x)=v H(x), the spacing threshold is the ordinary integral
of H and the limiting density is H divided by that integral.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

variable {P : Problem} {c₀ : ℝ} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ}

lemma total_lt_of_strict {g f : ℝ → ℝ} (hg : Positive g) (hf : Positive f)
    (hlt : ∀ x ∈ Icc (0:ℝ) 1, f x < g x) : total g < total f := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (g x)⁻¹ < (f x)⁻¹ := by
    simpa only [one_div] using div_lt_div_of_pos_left zero_lt_one (hf.pos _ hx) (hlt x hx)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hg.reciprocal hf.reciprocal (fun x hx => (h x ⟨hx.1.le, hx.2⟩).le)
      ⟨0, unit_left, h 0 unit_left⟩

theorem Family.of_pointwise
    (hp : ∀ c > c₀, ∀ x ∈ Icc (0:ℝ) 1, 0 < G c x)
    (hc : ContinuousOn (Function.uncurry G) (Ioi c₀ ×ˢ Icc 0 1))
    (hm : ∀ x ∈ Icc (0:ℝ) 1, StrictMonoOn (fun c => G c x) (Ioi c₀))
    (hl : ∃ c > c₀, ∀ x ∈ Icc (0:ℝ) 1, G c x < 1)
    (hu : ∃ c > c₀, ∀ x ∈ Icc (0:ℝ) 1, 1 < G c x) : Family c₀ G := by
  have hg (c) (h : c₀ < c) : Positive (G c) :=
    ⟨hp _ h, hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨h, hx⟩)⟩
  have h1 : Positive (fun _ => 1) := ⟨fun _ _ => zero_lt_one, continuousOn_const⟩
  have he : total (fun _ => 1) = 1 := by simp [total, cumulative]
  refine ⟨hp, hc, fun x hx => (hm x hx).monotoneOn, ?_, ?_, ?_⟩
  · exact fun a ha b hb hab =>
      total_lt_of_strict (hg b hb) (hg a ha) (fun x hx => hm x hx ha hb hab)
  · obtain ⟨c, h, hn⟩ := hl
    exact ⟨c, h, he.symm.trans_lt (total_lt_of_strict h1 (hg c h) hn)⟩
  · obtain ⟨c, h, hn⟩ := hu
    exact ⟨c, h, (total_lt_of_strict (hg c h) h1 hn).trans_eq he⟩

noncomputable def linearGauge (H : ℝ → ℝ) (c x : ℝ) := c / H x

theorem linear_family (h : Positive H) : Family 0 (linearGauge H) := by
  obtain ⟨m, M, hm, _, hb⟩ := h.bounds
  refine Family.of_pointwise (fun _ hc _ hx => div_pos hc (h.pos _ hx)) ?_ ?_ ?_ ?_
  · exact continuousOn_fst.div (h.cont.comp continuousOn_snd (fun _ hx => hx.2))
      (fun _ hx => (h.pos _ hx.2).ne')
  · exact fun _ hx _ _ _ _ hlt => (div_lt_div_iff_of_pos_right (h.pos _ hx)).mpr hlt
  · exact ⟨m/2, by positivity, fun _ hx => (div_lt_one (h.pos _ hx)).mpr
      ((half_lt_self hm).trans_le (hb _ hx).1)⟩
  · exact ⟨M+1, by linarith [(hb _ unit_left).1, (hb _ unit_left).2], fun _ hx =>
      (one_lt_div (h.pos _ hx)).mpr ((hb _ hx).2.trans_lt (lt_add_one _))⟩

theorem linear_cumulative (H : ℝ → ℝ) (c x : ℝ) :
    cumulative (linearGauge H c) x = (∫ u in (0:ℝ)..x, H u) / c := by
  simp only [cumulative, linearGauge, inv_div]
  exact intervalIntegral.integral_div c H

theorem linear_level (h : Positive H) :
    IsLevel 0 (linearGauge H) (∫ x in (0:ℝ)..1, H x) := by
  have hp := ((linear_family h).positive zero_lt_one).total_pos
  rw [total, linear_cumulative, div_one] at hp
  exact ⟨hp, by rw [total, linear_cumulative, div_self hp.ne']⟩

theorem linear_assumptions (hf : Fine P) (h : Positive H)
    (hl : SequentialLaw P (fun v x => v * H x)) (hbig : LongGapLaw P) :
    Assumptions P 0 (linearGauge H) := by
  apply Assumptions.of_edge_limits hf (linear_family h) hl hbig
  intro c _ x hx v _
  exact ⟨(le_div_iff₀ (h.pos x hx)).symm, (lt_div_iff₀ (h.pos x hx)).symm⟩

theorem linear_spacing (hf : Fine P) (h : Positive H)
    (hl : SequentialLaw P (fun v x => v * H x)) (hbig : LongGapLaw P) :
    let J := ∫ x in (0:ℝ)..1, H x
    Tendsto P.optimum atTop (𝓝 J) ∧
    ∀ M : ℕ → Menu, (∀ᶠ N in atTop, P.Valid N (M N)) →
      Tendsto (fun N => P.value N (M N)) atTop (𝓝 J) →
        Tendsto (fun N => ((M N).r:ℝ) / P.k N) atTop (𝓝 1) ∧
        TendstoUniformly (fun N => (M N).empirical)
          (fun x => (∫ u in (0:ℝ)..min 1 (max 0 x), H u) / J) atTop := by
  intro J
  have ha := linear_assumptions hf h hl hbig
  have hs : IsLevel 0 (linearGauge H) J := linear_level h
  refine ⟨ha.optimum_tendsto hs, fun M hm hv => ⟨ha.count_tendsto hs hm hv, ?_⟩⟩
  have he : distribution (linearGauge H J) =
      (fun x => (∫ u in (0:ℝ)..min 1 (max 0 x), H u) / J) :=
    funext fun _ => linear_cumulative _ _ _
  rw [← he]
  exact ha.empirical_tendsto hs hm hv

end StructureCompetition.Spacing
