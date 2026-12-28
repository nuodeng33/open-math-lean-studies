module

public import StructureCompetition.CubicTransition.FixedUpper
public import StructureCompetition.CubicTransition.FixedWitness

/-!
# Fixed folds: actual edge laws and the spacing limit

Both inputs to the sequential spacing theorem now follow from the
finite cubic menu tests. The dimension may vary along any sequence,
subject to k → ∞ and k/n → 0 with eventually positive denominators.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing

variable {d k φ : ℕ → ℕ} {t ζ X G c : ℝ} {x y : ℕ → ℝ} {s : Role}

theorem fixed_eventually_below (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hφ : StrictMono φ)
    (he : ∀ i, (fixedProblem d k t ζ).Edge (φ i) s (x i) (y i) ∧ x i < y i)
    (hX : X ∈ Icc (0:ℝ) 1) (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 X))
    (hG : Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop (𝓝 G))
    (hlt : G * fixedH t ζ X < c) :
    ∀ᶠ i in atTop, (fixedProblem d k t ζ).cost (φ i) s (x i) (y i) < c := by
  let R := fun i => x i + (1-y i)
  have hr : Tendsto R atTop (𝓝 1) := by
    simpa only [add_sub_cancel] using hx.add (hy.const_sub 1)
  have hrp := hr.eventually_const_lt zero_lt_one
  have hZ : Tendsto (fun i => R i ^ (1/t) * ζ) atTop (𝓝 ζ) := by
    simpa only [Real.one_rpow, one_mul] using
      (hr.rpow_const (Or.inl one_ne_zero) (p := 1/t)).mul_const ζ
  have hZu := hZ.eventually_lt_const hζ.2
  have hzm : ∀ᶠ i in atTop, R i ^ (1/t) * ζ ∈ Ico (0:ℝ) 1 := by
    filter_upwards [hrp,hZu] with i hi hi'
    exact ⟨mul_nonneg (Real.rpow_nonneg hi.le _) hζ.1,hi'⟩
  have hx' : Tendsto (fun i => x i / R i) atTop (𝓝 X) := by
    have h := hx.div hr one_ne_zero
    rw [div_one] at h
    exact h
  have hxm : ∀ᶠ i in atTop, x i / R i ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hrp] with i hi
    obtain ⟨ha,_,hb⟩ := (fixedProblem d k t ζ).edge_bounds _ (he i).1
    exact ⟨div_nonneg ha hi.le, (div_le_one hi).mpr (le_add_of_nonneg_right (sub_nonneg.mpr hb))⟩
  have hbound := (hG.mul (tendsto_fixedH ht hζ hX hZ hx' hzm hxm)).div hr one_ne_zero
  rw [div_one] at hbound
  filter_upwards [hφ.tendsto_atTop.eventually hd, (hk.comp hφ.tendsto_atTop).eventually_gt_atTop 0,
    hrp, hZu, hbound.eventually_lt_const hlt] with i hi hi' hρ hz hb
  exact (fixed_cost_upper ht hζ.1 hi hi' (he i).1 (he i).2 rfl hρ hz).trans_lt hb

/-- The same rule G H(X) holds for both outer intervals, interior gaps
converging to the walls, and gaps with G=0. -/
theorem fixed_sequential_law (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    SequentialLaw (fixedProblem d k t ζ) (fun G X => G * fixedH t ζ X) := by
  intro s φ hφ x y he X G hx hG
  change Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop (𝓝 G) at hG
  have hX : X ∈ Icc (0:ℝ) 1 := by
    apply isClosed_Icc.mem_of_tendsto hx
    refine Eventually.of_forall fun i => ?_
    obtain ⟨ha,hb,hc⟩ := (fixedProblem d k t ζ).edge_bounds _ (he i).1
    exact ⟨ha,hb.trans hc⟩
  have hk' : Tendsto (fun i => (k (φ i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hk.comp hφ.tendsto_atTop)
  have hy := sample_tendsto (y := y) (z := y) hk' hx hG (fun i => ⟨(he i).2.le,le_rfl⟩)
  refine tendsto_order.mpr ⟨?_,fun _ h => fixed_eventually_below ht hζ hd hk hφ he hX hx hy hG h⟩
  intro a ha
  rcases lt_or_ge a 0 with h|h
  · filter_upwards [hφ.tendsto_atTop.eventually hd] with i hi
    exact h.trans_le (fixed_cost_nonneg ht hζ.1 hi (he i).1 (he i).2)
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  exact (fixed_eventually_above ht hζ hd hk hkd hφ he hX hx hy hG (h.trans_lt hc) hc').mono
    fun _ hh => hc.trans_le hh

theorem fixed_edge_fine (t ζ : ℝ)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    Fine (fixedProblem d k t ζ) :=
  Fine.of_integer d hk (hk.eventually_ge_atTop 1) hd (Eventually.of_forall fun _ => rfl) hkd

theorem fixed_edge_assumptions (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    Assumptions (fixedProblem d k t ζ) 0 (linearGauge (fixedH t ζ)) :=
  fixed_assumptions (fixed_edge_fine t ζ hd hk hkd) ht hζ
    (fixed_sequential_law ht hζ hd hk hkd) (fixed_long_gap_law ht hζ hd hk hkd)

/-- The fixed-fold optimum, saturation of the budget, and uniform
convergence of the empirical CDF to the integral of H/J. -/
theorem fixed_edge_spacing (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    Tendsto (fixedProblem d k t ζ).optimum atTop (𝓝 (fixedJ t ζ)) ∧
    ∀ M : ℕ → Menu, (∀ᶠ N in atTop, (fixedProblem d k t ζ).Valid N (M N)) →
      Tendsto (fun N => (fixedProblem d k t ζ).value N (M N)) atTop (𝓝 (fixedJ t ζ)) →
        Tendsto (fun N => ((M N).r:ℝ)/k N) atTop (𝓝 1) ∧
        TendstoUniformly (fun N => (M N).empirical)
          (fun x => (∫ u in (0:ℝ)..min 1 (max 0 x), fixedH t ζ u) / fixedJ t ζ) atTop :=
  fixed_spacing (fixed_edge_fine t ζ hd hk hkd) ht hζ
    (fixed_sequential_law ht hζ hd hk hkd) (fixed_long_gap_law ht hζ hd hk hkd)

end StructureCompetition.CubicTransition
