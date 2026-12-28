module

public import StructureCompetition.CubicTransition.CriticalUpper
public import StructureCompetition.CubicTransition.CriticalWitness
public import StructureCompetition.CubicTransition.FixedUniform

/-! The critical edge law, uniform approximation on bounded gaps and the exact spacing assumptions. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {d k φ : ℕ → ℕ} {t α G X c ε z : ℝ} {s : Role} {x y : ℕ → ℝ}


theorem critical_eventually_below (ht : 1 ≤ t) (hd : ∀ᶠ N in atTop, 0 < d N)
    (hk : Tendsto k atTop atTop) (hφ : StrictMono φ)
    (he : ∀ i, (criticalProblem d k t α).Edge (φ i) s (x i) (y i) ∧ x i < y i)
    (hX : X ∈ Icc (0:ℝ) 1) (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 X))
    (hG : Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop (𝓝 G))
    (hlt : criticalL t α G X < c) :
    ∀ᶠ i in atTop, (criticalProblem d k t α).cost (φ i) s (x i) (y i) < c := by
  let K := fun i => (k (φ i):ℝ)
  let g := fun i => K i * (y i - x i)
  let v := fun i => enlargedGap t α (K i) (g i)
  have hk' := hk.comp hφ.tendsto_atTop
  have hK : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop.comp hk'
  have hg (i) : 0 ≤ g i := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (he i).2.le)
  have hG' : 0 ≤ G := ge_of_tendsto' hG hg
  have hv : Tendsto v atTop (𝓝 G) := by
    have h := hG.add ((hG.div_atTop hK).const_mul |t*α|)
    rw [mul_zero,add_zero] at h
    exact h
  have hvi : ∀ᶠ i in atTop, v i ∈ Ici (0:ℝ) := by
    filter_upwards [hK.eventually_gt_atTop 0] with i hi
    exact (hg i).trans (enlargedGap_ge t α hi (hg i))
  have hb := ((costBranch_cont ht α) G hG').tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv,hvi⟩)
  have hr := (criticalR_bounds ht).1
  have hM := (hx.rpow_const (p := criticalR t) (Or.inr hr.le)).add
    ((hy.const_sub 1).rpow_const (p := criticalR t) (Or.inr hr.le))
  have hp := criticalM_pos ht hX
  have hw := hM.rpow_const (p := t+1) (Or.inl hp.ne')
  have hw' := Real.rpow_pos_of_pos hp (t+1)
  have hh := (hb.div hw hw'.ne').eventually_lt_const hlt
  filter_upwards [hφ.tendsto_atTop.eventually hd,hk'.eventually_gt_atTop 0,
    critical_norm_pos hK α,hw.eventually_const_lt hw',hh] with i hn hi hz hpos h
  exact ((le_div_iff₀ hpos).mpr
    (critical_cost_upper ht hz.le hn hi (he i).1 (he i).2)).trans_lt h

theorem critical_sequential_law (ht : 1 ≤ t) (α : ℝ)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    SequentialLaw (criticalProblem d k t α) (criticalL t α) := by
  intro s φ hφ x y he X G hx hG
  change Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop (𝓝 G) at hG
  have hX : X ∈ Icc (0:ℝ) 1 := by
    apply isClosed_Icc.mem_of_tendsto hx
    refine Eventually.of_forall fun i => ?_
    obtain ⟨ha,hb,hc⟩ := (criticalProblem d k t α).edge_bounds _ (he i).1
    exact ⟨ha,hb.trans hc⟩
  obtain ⟨hd',hkp,hk',_⟩ := fixed_sizes hd hk hkd hφ
  have hy := sample_tendsto (y := y) (z := y) hk' hx hG (fun i => ⟨(he i).2.le,le_rfl⟩)
  refine tendsto_order.mpr ⟨?_, fun _ h =>
    critical_eventually_below ht hd hk hφ he hX hx hy hG h⟩
  intro a ha
  rcases lt_or_ge a 0 with h|h
  · filter_upwards [hd',hkp,critical_norm_pos hk' α] with i hn hi hz
    rw [critical_factor _ _ _ _ _ _ _ _ hi]
    exact h.trans_le (mul_nonneg (by positivity)
      (fixed_cost_nonneg (k := k) ht hz.le hn (critical_edge_fixed (he i).1) (he i).2))
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  exact (critical_eventually_above ht hd hk hkd hφ he hX hx hy hG (h.trans_lt hc) hc').mono
    fun _ hh => hc.trans_le hh

theorem critical_edge_fine (t α : ℝ)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    Fine (criticalProblem d k t α) :=
  Fine.of_integer d hk (hk.eventually_ge_atTop 1) hd (Eventually.of_forall fun _ => rfl) hkd

lemma criticalL_zero (ht : 1 ≤ t) (α z : ℝ) : criticalL t α 0 z = 0 := by
  unfold criticalL costBranch
  split
  next h =>
    have hα : 0 ≤ α := by linarith
    rw [max_eq_right (by have hh : 0 < t := by linarith
                         exact sub_nonpos.mpr (mul_nonneg hh.le hα)),
      zero_div,Real.zero_rpow (by linarith : t+1 ≠ 0),zero_div]
  · rw [zero_mul,zero_div]

/-- Uniform on bounded scaled gaps, including coincident wall nodes. -/
theorem critical_uniform_edge_law (ht : 1 ≤ t) (α : ℝ)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s x y, (criticalProblem d k t α).Edge N s x y →
      (k N:ℝ)*(y-x) ≤ B → ∀ z ∈ Icc x y,
      |(criticalProblem d k t α).cost N s x y - criticalL t α ((k N:ℝ)*(y-x)) z| < ε := by
  have hu := edge_limit_uniform (critical_edge_fine t α hd hk hkd)
    (critical_sequential_law ht α hd hk hkd) (criticalL_cont ht α) B hε
  have hK : Tendsto (fun N => (k N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hd,hk.eventually_gt_atTop 0,critical_norm_pos hK α,hu] with N hn hi hz hN
  intro s x y he hB z hzm
  rcases ((criticalProblem d k t α).edge_bounds _ he).2.1.eq_or_lt with rfl|hxy
  · rw [critical_factor _ _ _ _ _ _ _ _ hi,fixed_cost_degenerate ht hz.le hn (critical_edge_fixed he),mul_zero,
      sub_self,mul_zero,criticalL_zero ht,sub_zero,abs_zero]
    exact hε
  exact hN s x y he hxy hB z hzm

theorem critical_edge_assumptions (ht : 1 ≤ t) (hα : α < 1/t)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    Assumptions (criticalProblem d k t α) 0 (criticalG t α) :=
  critical_assumptions (critical_edge_fine t α hd hk hkd) ht hα
    (critical_sequential_law ht α hd hk hkd) (critical_long_gap_law ht α hd hk hkd)

end StructureCompetition.CubicTransition
