import ParityRadius

/-! Uniform control over every time, on every bounded energy sublevel.
    This proof never presupposes stability of the signs of the tied gates. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η A : ℝ} {Y : ℕ → State} {U V : Hidden}

private theorem zero_lim (F : Hidden → ℝ) {U : ℕ → Hidden} (hb : ∀ j, F (U j) = 0)
    (hu : Tendsto U atTop (𝓝 V)) (hc : Continuous F) : F V = 0 := by
  have ht : Tendsto (fun n => F (U n)) atTop (𝓝 (F V)) := (hc.tendsto V).comp hu
  have he : (fun n => F (U n)) = fun _ : ℕ => (0:ℝ) := funext hb
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem balance_cont {U : ℕ → Hidden} (hb : ∀ j, balanced (U j))
    (hu : Tendsto U atTop (𝓝 V)) : balanced V := by
  let F := fun W : Hidden => ∑ i : Site, weight eps i * label i * max (g W i) 0
  exact zero_lim F hb hu (by unfold F g gate;fun_prop)

theorem distSq_zero {P : ℕ → State} {U : ℕ → Hidden}
    (ha : Tendsto (fun n => a (P n)) atTop (𝓝 0))
    (hp : Tendsto (fun n => u (P n)) atTop (𝓝 V))
    (hu : Tendsto U atTop (𝓝 V)) :
    Tendsto (fun n => distSq (U n) (P n)) atTop (𝓝 0) := by
  have hc : Continuous (fun W : Hidden => size W) := by unfold size; fun_prop
  simpa only [Function.comp_apply,distSq,sub_self,size,Prod.fst_zero,Prod.snd_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero] using
    (((hc.tendsto (V-V)).comp (hp.sub hu)).add (ha.pow 2))

theorem radius_zero {P : ℕ → State}
    (hd : Tendsto (fun n => distSq V (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => a (P n)) atTop (𝓝 0) ∧
      Tendsto (fun n => u (P n)) atTop (𝓝 V) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n h
    change distSq V (P n) < ε^2 at h
    unfold distSq at h
    rw [Real.dist_eq,sub_zero]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [sq_abs]
    linarith [size_ge (u (P n)-V),sq_nonneg ‖u (P n)-V‖]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n h
    change distSq V (P n) < ε^2 at h
    unfold distSq at h
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [size_ge (u (P n)-V),sq_nonneg (a (P n))])

theorem rare_local (he : 0 < η) (he' : η ≤ ηA) (ht : Tight η) (A : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ Y U, ToEnd η Y U → energy (unpack (Y 0)) ≤ A →
      energy (unpack (Y 0)) - size U < δ → ∀ n,
      distSq U (Y n) < ε ∧ |curvature η (Y n)-limitQ η U| < ε := by
  by_contra! h
  choose Y U hy hi hz n hn using (fun k : ℕ => h (1/((k:ℝ)+1)) (by positivity))
  have hc (j : ℕ) : U j ∈ Metric.closedBall (0:Hidden) (A+1) := by
    have h1 := ht.1 _ _ (hy j) 0
    simp only [spent,range_zero,sum_empty,add_zero] at h1
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [sq_nonneg (a (Y j 0)),hi j,size_ge (U j),sq_nonneg (‖U j‖-1/2)]
  obtain ⟨V,_,φ,hφ,hu⟩ := (isCompact_closedBall _ _).tendsto_subseq hc
  have hb (j : ℕ) : balanced (U (φ j)) := by
    have h := hy (φ j)
    exact cluster_balance he h.1 h.2.2.2.1 (φ:=id) strictMono_id h.2.2.2.2
  have hv := balance_cont hb hu
  let P := fun j => Y (φ j) (n (φ j))
  have hv' : Tendsto (fun j => size (U (φ j)-V)) atTop (𝓝 0) := by
    have hs : Continuous (fun W : Hidden => size (W-V)) := by unfold size; fun_prop
    simpa only [Function.comp_apply,sub_self,size,Prod.fst_zero,Prod.snd_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero] using (hs.tendsto V).comp hu
  have hr : Tendsto (fun j => distSq V (P j)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    obtain ⟨δ,hδ,hb⟩ := local_control he he' ht A hv hr
    have hm : Tendsto (fun j => 1/((φ j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    filter_upwards [hm.eventually (gt_mem_nhds hδ),hv'.eventually (gt_mem_nhds hδ)] with j hj hj'
    have hn' : 0 ≤ distSq V (P j) := by unfold distSq size;positivity
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn']
    exact hb _ _ (hy (φ j)) (hi (φ j)) hj' ((hz (φ j)).trans hj) (n (φ j))
  obtain ⟨ha,hp⟩ := radius_zero hr
  have hs := distSq_zero ha hp hu
  have ht' : Tendsto (fun j => limitQ η (U (φ j))) atTop (𝓝 (limitQ η V)) :=
    (show Continuous (limitQ η) by unfold limitQ g gate; fun_prop).continuousAt.tendsto.comp hu
  have hd := ((curvature_limit η ha hp).sub ht').abs
  rw [sub_self,abs_zero] at hd
  obtain ⟨j,hj,hj'⟩ := ((hs.eventually (gt_mem_nhds hε)).and
      (hd.eventually (gt_mem_nhds hε))).exists
  exact (hn (φ j) hj).not_gt hj'

end MAIS.CoinLine.Parity
