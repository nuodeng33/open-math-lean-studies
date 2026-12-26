import Ch4.Fixed

/-! Chapter 4 §4.5. Both the true joint distance and the one-readout
distance at the prescribed prefix are uniformly comparable to the
linear residual plus the smaller singular value. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix
noncomputable section

theorem fixed_upper {K : Set Ordinary} (hK : IsCompact K) (hs : ∀ u ∈ K, regular u) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ K, fixedCost u ≤ C*regError u := by
  have hc : ContinuousOn observe K :=
    fun u hu => (smooth_observe (reg_good (hs u hu))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let A := 1+2*‖eucl.toContinuousLinearMap‖
  have hA : 0 < A := by unfold A; positivity
  let R := max B (A*B+B)
  let J : Set (Ordinary × Coordinates) := K ×ˢ closedBall (0 : Coordinates) R
  have hj : IsCompact J := hK.prod (isCompact_closedBall _ _)
  let f : Ordinary × Coordinates → EPair := fun t => encode (update t.1 t.2)
  have hl : LocallyLipschitzOn J f := by
    intro t ht
    have h : ContDiffAt ℝ 1 f t := encode.contDiff.contDiffAt.comp t
      (smooth_update t (reg_good (hs t.1 ht.1)))
    obtain ⟨l,V,hV,h'⟩ := h.exists_lipschitzOnWith
    exact ⟨l,V,mem_nhdsWithin_of_mem_nhds hV,h'⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hj
  refine ⟨(L:ℝ)+1,by positivity,?_⟩
  intro u hu
  obtain ⟨r,hr,hd⟩ := rank_projection (observe u)
  have hb : regError u ≤ A*B := by
    have h0 : RankOne 0 := ⟨rfl,fun i j => by simp⟩
    refine (residual_le _ _ h0).trans ?_
    rw [dist_zero_right]
    exact mul_le_mul_of_nonneg_left (hB _ hu) hA.le
  have hm : (u,observe u) ∈ J :=
    ⟨hu,mem_closedBall.mpr (by rw [dist_zero_right];exact (hB _ hu).trans (le_max_left ..))⟩
  have hn : (u,r) ∈ J := by
    refine ⟨hu,mem_closedBall.mpr ?_⟩
    have ho : dist (observe u) 0 ≤ B := by rw [dist_zero_right];exact hB _ hu
    exact (dist_triangle _ (observe u) _).trans
      ((add_le_add (hd.trans hb) ho).trans (le_max_right ..))
  have hd' := hL.dist_le_mul _ hn _ hm
  change dist (encode (update u r)) (encode (update u (observe u))) ≤
    (L : ℝ)*dist (u,r) (u,observe u) at hd'
  have hm' : dist (u,r) (u,observe u) = dist r (observe u) :=
    by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  rw [update_read (reg_good (hs _ hu)),hm',dist_comm] at hd'
  have hh := image_closure_subset_closure_image encode.continuous
    (mem_image_of_mem _ (rank_fixed (hs u hu) hr))
  rw [fixedCost,←infDist_closure]
  exact (infDist_le_dist_of_mem hh).trans
    (hd'.trans (mul_le_mul (by linarith) hd dist_nonneg (by positivity)))

theorem regular_comparison {K : Set Ordinary} (hK : IsCompact K) (hs : ∀ u ∈ K, regular u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ K,
      c*regError u ≤ cost u ∧ cost u ≤ fixedCost u ∧ fixedCost u ≤ C*regError u := by
  obtain ⟨c,hc,hlo⟩ := lower_regular hK (fun _ hu => reg_good (hs _ hu))
  obtain ⟨C,hC,hup⟩ := fixed_upper hK hs
  exact ⟨c,C,hc,hC,fun u hu => ⟨hlo u hu,cost_le_fixed (hs u hu),hup u hu⟩⟩

#print axioms fixed_upper
#print axioms regular_comparison
end
end MultiplicationBudget.RegularB
