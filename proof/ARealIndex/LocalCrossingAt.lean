module

public import ARealIndex.LocalCrossing
public import ARealIndex.SphereSmooth

@[expose] public section
namespace MultiplicationBudget.ARealIndex
open Set Filter Topology
noncomputable section

theorem continuous_dz_at (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (h : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => f q.1 q.2) p) :
    ContinuousAt (fun q : ℝ × ℝ => dz f q.1 q.2) p := by
  have H := h.fderiv_right (m:=0) (by norm_num)
  have he := h.eventually (by norm_num)
  apply (H.clm_apply (contDiffAt_const (c := ((0,1):ℝ × ℝ)))).continuousAt.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact dz_fderiv_at f q.1 q.2 (hq.differentiableAt (by norm_num))

-- Only local differentiability/continuity about the entire t=0 line, no global claim.
theorem local_crossing_at (H J : ℝ → ℝ → ℝ) (c b : ℝ)
    (hc : c ≠ 0) (hb : b ≠ 0)
    (hH : ∀ y, ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (0,y))
    (hJ : ∀ y, ContinuousAt (fun p : ℝ × ℝ => J p.1 p.2) (0,y))
    (h₀ : ∀ y, H 0 y = 4*c*y^3+b)
    (hJ₀ : ∀ y, J 0 y = 3*c*y^2) :
    ∃ y₀ ε δ : ℝ, y₀ ≠ 0 ∧ H 0 y₀ = 0 ∧ 0 < ε ∧ 0 < δ ∧
      ∀ t, |t| < δ →
        (∃! y : ℝ, y ∈ Icc (y₀-ε) (y₀+ε) ∧ H t y = 0) ∧
        ∀ y ∈ Icc (y₀-ε) (y₀+ε), 0 < c*dz H t y ∧ 0 < c*J t y := by
  obtain ⟨y₀,hy₀,hyne⟩ := cubic_root c b hc hb
  have hroot : H 0 y₀ = 0 := (h₀ y₀).trans hy₀
  have hD₀ : dz H 0 y₀ = 12*c*y₀^2 := by
    unfold dz
    rw [show H 0 = fun y => 4*c*y^3+b from funext h₀]
    have D := (((hasDerivAt_id y₀).pow 3).const_mul (4*c)).add_const b
    convert HasDerivAt.deriv D using 1
    all_goals norm_num [id_eq]
    ring
  have hp1 : 0<c*dz H 0 y₀ := by
    rw [hD₀]
    have hh : 0 < c^2*y₀^2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hyne)
    nlinarith
  have hp2 : 0<c*J 0 y₀ := by
    rw [hJ₀]
    have hh : 0 < c^2*y₀^2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hyne)
    nlinarith
  have hD : ∀ᶠ p in 𝓝 ((0,y₀):ℝ × ℝ), 0<c*dz H p.1 p.2 :=
    ContinuousAt.eventually_lt continuousAt_const (continuousAt_const.mul (continuous_dz_at H _ (hH y₀))) hp1
  have hT : ∀ᶠ p in 𝓝 ((0,y₀):ℝ × ℝ), 0<c*J p.1 p.2 :=
    ContinuousAt.eventually_lt continuousAt_const (continuousAt_const.mul (hJ y₀)) hp2
  have hDiff := (hH y₀).eventually (by norm_num)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp ((hD.and hT).and hDiff)
  let ε := r/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hbox (t y : ℝ) (ht : |t|<r) (hy : y∈Icc (y₀-ε) (y₀+ε)) :
      dist (t,y) (0,y₀)<r := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    refine ⟨ht,?_⟩
    rw [abs_lt]
    dsimp [ε] at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hsign (t y : ℝ) (ht : |t| < r) (hy : y ∈ Icc (y₀-ε) (y₀+ε)) :
      0 < c*dz H t y ∧ 0 < c*J t y := (hball (hbox t y ht hy)).1
  have hsmooth (t y : ℝ) (ht : |t|<r) (hy : y∈Icc (y₀-ε) (y₀+ε)) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (t,y) := (hball (hbox t y ht hy)).2
  have hslice (t : ℝ) (ht : |t|<r) :
      ContinuousOn (fun y => c*H t y) (Icc (y₀-ε) (y₀+ε)) := by
    intro y hy
    have hp : ContinuousAt (fun y : ℝ => (t,y)) y := by fun_prop
    exact (continuousAt_const.mul ((hsmooth t y ht hy).continuousAt.comp (f:=fun y : ℝ => (t,y)) hp)).continuousWithinAt
  have hmono (t : ℝ) (ht : |t| < r) :
      StrictMonoOn (fun y => c*H t y) (Icc (y₀-ε) (y₀+ε)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hslice t ht)
    intro y hy
    have HD : DifferentiableAt ℝ (H t) y := by
      have hp : DifferentiableAt ℝ (fun y : ℝ => (t,y)) y := by fun_prop
      exact ((hsmooth t y ht (interior_subset hy)).differentiableAt (by norm_num)).comp y hp
    rw [(HD.hasDerivAt.const_mul c).deriv]
    exact (hsign t y ht (interior_subset hy)).1
  have hleft : c*H 0 (y₀-ε) < 0 := by
    have hm := hmono 0 (by simpa using hr)
      (left_mem_Icc.mpr (by linarith : y₀-ε ≤ y₀+ε))
      (show y₀ ∈ Icc (y₀-ε) (y₀+ε) by constructor <;> linarith)
      (by linarith : y₀-ε < y₀)
    simpa [hroot] using hm
  have hright : 0 < c*H 0 (y₀+ε) := by
    have hm := hmono 0 (by simpa using hr)
      (show y₀ ∈ Icc (y₀-ε) (y₀+ε) by constructor <;> linarith)
      (right_mem_Icc.mpr (by linarith : y₀-ε ≤ y₀+ε))
      (by linarith : y₀ < y₀+ε)
    simpa [hroot] using hm
  have hrow (y : ℝ) : ContinuousAt (fun t => c*H t y) 0 := by
    have hp : ContinuousAt (fun t : ℝ => (t,y)) 0 := by fun_prop
    exact continuousAt_const.mul ((hH y).continuousAt.comp (f:=fun t : ℝ => (t,y)) hp)
  have hL : ∀ᶠ t in 𝓝 (0:ℝ), c*H t (y₀-ε)<0 :=
    ContinuousAt.eventually_lt (hrow _) continuousAt_const hleft
  have hR : ∀ᶠ t in 𝓝 (0:ℝ), 0<c*H t (y₀+ε) :=
    ContinuousAt.eventually_lt continuousAt_const (hrow _) hright
  obtain ⟨s,hs,hsball⟩ := Metric.eventually_nhds_iff.mp (hL.and hR)
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  refine ⟨y₀,ε,δ,hyne,hroot,hε,hδ,?_⟩
  intro t ht
  have htr : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
  have hts : |t| < s := lt_of_lt_of_le ht (min_le_right _ _)
  have hv' := hsball (y:=t) (by simpa [Real.dist_eq] using hts)
  have hav : 0 ∈ Icc (c*H t (y₀-ε)) (c*H t (y₀+ε)) :=
    ⟨le_of_lt hv'.1,le_of_lt hv'.2⟩
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc (f := fun y => c*H t y)
    (show y₀-ε ≤ y₀+ε by linarith) (hslice t htr) hav
  have hz : H t y = 0 := (mul_eq_zero.mp hzero).resolve_left hc
  refine ⟨⟨y,⟨hy,hz⟩,?_⟩,fun z hz => hsign t z htr hz⟩
  intro z hz'
  exact (hmono t htr).injOn hz'.1 hy (by simp [hz'.2,hz])

end
end MultiplicationBudget.ARealIndex
