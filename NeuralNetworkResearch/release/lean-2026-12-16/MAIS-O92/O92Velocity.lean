import O92ReLU
import O92Clarke

/-! # MAIS-O92: differential inequalities for every allowed velocity
Gap minus gate height is monotone whenever the gate height lies in [0,1].
This stronger linear barrier avoids a quadratic integration argument. -/
open Set Filter Topology Real
namespace O92.Death
noncomputable section

variable {G : Type*} [Fintype G] [AddGroup G]

def summand (p d : Param G) (j : G) :=
  weight p j * (s d * g j p + s p * g j d)

theorem derivative (p d : Param G) :
    fderiv ℝ active p d = ((∑ j, summand p d j) / Z p) / time G := by
  have chain (A : Param G →L[ℝ] ℝ) : HasDerivAt (fun t : ℝ => A (p + t • d)) (A d) 0 :=
    by simpa only [Function.comp_def] using A.hasFDerivAt.comp_hasDerivAt (0:ℝ) (along p d)
  have each (j : G) : HasDerivAt (fun t : ℝ => weight (p + t • d) j) (summand p d j) 0 := by
    simpa [summand,weight] using ((chain s).mul (chain (g j))).exp
  have hz : HasDerivAt (fun t : ℝ => Z (p+t • d)) (∑ j, summand p d j) 0 :=
    HasDerivAt.fun_sum fun j _ => each j
  refine (first smooth_active p d).unique ?_
  have hn : Z (p+(0:ℝ) • d) ≠ 0 := (Z_pos _).ne'
  simpa [active] using ((((hz.log hn).sub_const (Base G)).div_const (time G)).const_add (Base G))

variable {p v : Param G}

theorem vel_nonpos (h : Safe p) (hv : -v ∈ clarke full p)
    (d : Param G) (hd : ∀ j, 0 ≤ summand p d j) : inner ℝ v d ≤ 0 := by
  have h0 : 0 ≤ fderiv ℝ active p d := by
    rw [derivative]
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => hd j) (Z_pos p).le) (time_pos G).le
  have hc := clarke_max hv smooth_active ((near_safe h).mono fun _ hy => clamp hy) (-d)
  rwa [inner_neg_left,inner_neg_right,neg_neg,map_neg,max_eq_right (neg_nonpos.mpr h0)] at hc

theorem vel_zero (h : Safe p) (hv : -v ∈ clarke full p)
    (d : Param G) (hd : ∀ j, summand p d j = 0) : inner ℝ v d = 0 := by
  apply le_antisymm (vel_nonpos h hv d fun j => (hd j).ge)
  have hn : ∀ j, 0 ≤ summand p (-d) j := by
    intro j
    rw [show summand p (-d) j = -summand p d j by simp only [summand,map_neg];ring,hd j,neg_zero]
  simpa using vel_nonpos h hv (-d) hn

theorem inactive (h : Safe p) (hv : -v ∈ clarke full p) (hs : s p < 0) :
    v = 0 := by
  have he : full =ᶠ[𝓝 p] fun _ => Base G := by
    filter_upwards [near_safe h,(s (G:=G)).continuous.continuousAt.eventually
      (gt_mem_nhds hs)] with q hq hsq
    exact neg_gate hq hsq.le
  have hx := clarke_eq hv contDiff_const he v
  simpa using hx

theorem gap_nn (h : Safe p) (j : G) : 0 ≤ g j p := by
  by_cases hj : j = 0
  · simp [hj,g]
  · exact zero_le_one.trans (h.2 j hj).le

variable [DecidableEq G]
def axis (i : Fin 3) (a : G) : Param G := EuclideanSpace.single (i,a) 1

omit [AddGroup G] in
@[simp] theorem axis_inner (v : Param G) (i : Fin 3) (a : G) :
    inner ℝ v (axis i a) = v (i,a) := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem every_input (h : Safe p) (hv : -v ∈ clarke full p)
    (i : Fin 3) (hi : i ≠ 2) (a : G) : v (i,a) ≤ 0 ∧ (a ≠ 0 → v (i,a) = 0) := by
  have hg (j : G) : g j (axis i a) = 0 := by
    simp [g,axis,EuclideanSpace.single_apply, Ne.symm hi]
  rw [← axis_inner v i a]
  constructor
  · apply vel_nonpos h hv
    intro j
    have hs : 0 ≤ s (axis i a) := by
      simp [s,inp,axis,EuclideanSpace.single_apply]
      split_ifs <;> norm_num
    rw [summand,hg,mul_zero,add_zero]
    exact mul_nonneg (exp_pos _).le (mul_nonneg hs (gap_nn h j))
  · intro ha
    apply vel_zero h hv
    intro j
    have hs : s (axis i a) = 0 := by
      simp [s,inp,axis,EuclideanSpace.single_apply,Ne.symm ha]
    simp [summand,hg,hs]

theorem zero_output (h : Safe p) (hv : -v ∈ clarke full p) (hs : s p = 0) (j : G) :
    v (2,j) = 0 := by
  rw [← axis_inner v 2 j]
  apply vel_zero h hv
  intro k
  rw [summand,hs]
  simp [s,inp,axis,EuclideanSpace.single_apply] 

def down : Param G := axis 0 0 + axis 1 0
theorem s_down : s (down (G:=G)) = 2 := by
  norm_num [s,inp,down,axis,EuclideanSpace.single_apply]
theorem g_down (j : G) : g j down = 0 := by
  simp [g,down,axis,EuclideanSpace.single_apply]

theorem barrier (h : Safe p) (hv : -v ∈ clarke full p)
    (hs : 0 ≤ s p) (hu : s p ≤ 1) (j : G) (hj : j ≠ 0) : s v ≤ g j v := by
  let d : Param G := down - axis 2 j + axis 2 0
  have hd : s d = 2 := by
    simp [d,map_add,map_sub,s_down,show s (axis 2 j) = 0 by
      simp [s,inp,axis,EuclideanSpace.single_apply], show s (axis 2 (0:G)) = 0 by
      simp [s,inp,axis,EuclideanSpace.single_apply]]
  have hm (k : G) : 0 ≤ summand p d k := by
    rw [summand,hd]
    apply mul_nonneg (exp_pos _).le
    by_cases hk : k = 0
    · simp [hk,g]
    have hlo : -2 ≤ g k d := by
      simp only [d,map_add,map_sub,g_down]
      simp [g,axis,EuclideanSpace.single_apply, hk, Ne.symm hj]
      split_ifs <;> norm_num
    nlinarith [h.2 k hk,mul_le_mul_of_nonneg_left hlo hs]
  have hh := vel_nonpos h hv d hm
  simp only [d,down,inner_add_right,inner_sub_right,axis_inner] at hh
  simp only [s,g,inp,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,co_apply]
  linarith

variable [Nontrivial G]
theorem descent (h : Safe p) (hv : -v ∈ clarke full p) (hs : 0 < s p) :
    s v ≤ -1 / time G := by
  have he : full =ᶠ[𝓝 p] active := by
    filter_upwards [near_safe h,(s (G:=G)).continuous.continuousAt.eventually
      (lt_mem_nhds hs)] with q hq hsq
    exact pos_gate hq hsq.le
  have heq := clarke_eq hv smooth_active he down
  rw [inner_neg_left,derivative, show inner ℝ v down = s v by
    simp [down,s,inp,inner_add_right]] at heq
  obtain ⟨k,hk⟩ := exists_ne (0:G)
  let U := (Finset.univ : Finset G).erase 0
  have hw : 1 ≤ ∑ j ∈ U, weight p j := by
    refine le_trans (b:=weight p k) (one_le_exp_iff.mpr (mul_nonneg hs.le (gap_nn h k))) ?_
    exact Finset.single_le_sum (f:=weight p) (fun j _ => (exp_pos _).le)
      (show k ∈ U from Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
  have hge : 2 * ∑ j ∈ U, weight p j ≤ ∑ j ∈ U, summand p down j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [summand,s_down,g_down,mul_zero,add_zero,mul_comm 2 (weight p j)]
    exact mul_le_mul_of_nonneg_left (by linarith [h.2 j (Finset.mem_erase.mp hj).1]) (exp_pos _).le
  have hz : Z p ≤ ∑ j, summand p down j := by
    unfold Z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:G)),
        ← Finset.add_sum_erase _ (summand p down) (Finset.mem_univ (0:G))]
    have h0 : weight p 0 = 1 := by simp [weight,g]
    have h0' : summand p down 0 = 0 := by simp [summand,g]
    rw [h0,h0',zero_add]
    apply le_trans _ hge
    rw [two_mul]
    exact add_le_add_right hw _
  have hlo : 1 ≤ (∑ j, summand p down j) / Z p := (one_le_div (Z_pos p)).mpr hz
  have hl := div_le_div_of_nonneg_right hlo (time_pos G).le
  rw [neg_div]
  linarith

end
end O92.Death
