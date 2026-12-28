module

public import Ch4.Bounds
public import PairBSmooth.Obstruction

@[expose] public section

/-! Chapter 4 §4.6. Project the two linear equations, control the induced
change of the minors uniformly and combine the reciprocal and finite
repairs. All estimates are made on compact sets of recovered coordinates. -/
namespace MultiplicationBudget.BUniform
open Set Metric PairB PairBBound
noncomputable section

def minors (v : State) := minor (x v.1) (hom v.1 v.2.1 v.2.2)

theorem smooth_homogeneous (s : State) :
    ContDiffAt ℝ 1 (fun v : State => hom v.1 v.2.1 v.2.2) s :=
  PairBSmooth.smooth_hom

theorem smooth_minors (s : State) : ContDiffAt ℝ 1 minors s := by
  have hx : ContDiffAt ℝ 1 (fun v : State => x v.1) s := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [x] <;> fun_prop
  have hy := smooth_homogeneous s
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact ((contDiffAt_pi.mp hx i).mul (contDiffAt_pi.mp hy j)).sub
    ((contDiffAt_pi.mp hx j).mul (contDiffAt_pi.mp hy i))

theorem rank_after_projection {K : Set Data} (hK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z ∈ K, ∀ v : Angle, cost z v ≤ 1 →
      rankError (project z v.1.1 v.1.2) v.1.1 v.1.2 ≤ L*cost z v := by
  let J := cthickening 1 K ×ˢ circle
  have hj : IsCompact J := hK.cthickening.prod circle_compact
  have hl : LocallyLipschitzOn J minors := by
    intro t _
    obtain ⟨l,V,hV,h⟩ := (smooth_minors t).exists_lipschitzOnWith
    exact ⟨l,V,mem_nhdsWithin_of_mem_nhds hV,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hj
  refine ⟨(L:ℝ)+1,le_add_of_nonneg_left L.coe_nonneg,?_⟩
  intro z hz v hv
  let w := project z v.1.1 v.1.2
  have hd : dist w z ≤ cost z v := correction_size z v
  have hm : (z,v.1) ∈ J :=
    ⟨mem_cthickening_of_dist_le _ _ _ _ hz (by rw [dist_self];norm_num),v.property⟩
  have hn : (w,v.1) ∈ J := ⟨mem_cthickening_of_dist_le _ _ _ _ hz (hd.trans hv),v.property⟩
  have hp := hL.dist_le_mul _ hn _ hm
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hp
  have hb : ‖minors (z,v.1)‖ ≤ cost z v :=
    le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
  change ‖minors (w,v.1)‖ ≤ _
  have ht := dist_triangle (minors (w,v.1)) (minors (z,v.1)) 0
  rw [dist_zero_right,dist_zero_right] at ht
  rw [add_mul,one_mul]
  exact ht.trans (add_le_add (hp.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)) hb)

theorem zero_pass : criterion 0 := by
  right
  refine ⟨rfl,rfl,?_⟩
  intro i j
  have h : x 0 = 0 := by funext k;fin_cases k <;> simp [x]
  rw [h];simp

theorem projected {K : Set Data} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ e : ℝ, 0 ≤ e → minimum z ≤ e →
      Real.sqrt e ≤ 1 → Repair z (Real.sqrt e) C := by
  obtain ⟨L,hL,hbound⟩ := rank_after_projection hK
  obtain ⟨A,hA,ha⟩ := uniform_circle (K:=cthickening 1 K) hK.cthickening
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f:=fun x => x) continuousOn_id
  let C := max (A*L+1) (3*L*|B|)
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < A*L+1) (le_max_left ..)
  refine ⟨C,hc,?_⟩
  intro z hz e he hmin hs
  let δ := Real.sqrt e
  have hd : 0 ≤ δ := Real.sqrt_nonneg _
  have hd2 : δ^2=e := Real.sq_sqrt he
  by_cases hzero : e=0
  · obtain ⟨v,hv⟩ := minimum_attained z
    have hm : minimum z = 0 := le_antisymm (hmin.trans_eq hzero)
      ((cost_nonneg z v).trans_eq hv.symm)
    exact ⟨z,(minimum_zero z).mp hm,by rw [dist_self]; exact mul_nonneg hc.le hd⟩
  have hdp : 0 < δ := Real.sqrt_pos.mpr (lt_of_le_of_ne he (Ne.symm hzero))
  by_cases hsmall : L*δ ≤ 1/3
  · obtain ⟨v,hv⟩ := minimum_attained z
    let w := project z v.1.1 v.1.2
    have hcost : cost z v ≤ e := hv.symm.trans_le hmin
    have hed : e ≤ δ := hd2.symm.trans_le (by rw [sq];exact mul_le_of_le_one_right hd hs)
    have hcost1 : cost z v ≤ 1 := hcost.trans (hed.trans hs)
    have hw : w ∈ cthickening 1 K := mem_cthickening_of_dist_le _ _ _ _ hz
      ((correction_size z v).trans hcost1)
    have hrank : rankError w v.1.1 v.1.2 ≤ (L*δ)^2 := by
      refine (hbound z hz v hcost1).trans ?_
      rw [mul_pow,hd2]
      exact mul_le_mul (by nlinarith only [hL]) hcost (cost_nonneg ..) (sq_nonneg _)
    obtain ⟨w',hw',h'⟩ := ha w hw v.1 v.property v.property (projection z v.property)
      (L*δ) (mul_pos hp hdp) hsmall hrank
    refine ⟨w',hw',(dist_triangle w' w z).trans ?_⟩
    calc
      _ ≤ A*(L*δ)+δ := add_le_add h' ((correction_size z v).trans (hcost.trans hed))
      _ = (A*L+1)*δ := by ring
      _ ≤ C*δ := mul_le_mul_of_nonneg_right (le_max_left ..) hd
  refine ⟨0,zero_pass,?_⟩
  rw [dist_zero_left]
  calc
    _ ≤ |B| := (hB z hz).trans (le_abs_self _)
    _ ≤ |B| * (3*(L*δ)) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = 3*L*|B| * δ := by ring
    _ ≤ C*δ := mul_le_mul_of_nonneg_right (le_max_right ..) hd

#print axioms minors
#print axioms smooth_homogeneous
#print axioms smooth_minors
#print axioms rank_after_projection
#print axioms zero_pass
#print axioms projected
end
end MultiplicationBudget.BUniform
