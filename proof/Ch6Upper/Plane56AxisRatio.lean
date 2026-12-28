module
public import Ch6Upper.Plane56AxisSeed

@[expose] public section

/-! The degree-drop face and the next coefficient of a unit target.
All closures and distances here use the full 57 Euclidean coefficients. -/
namespace Ch6Upper.Plane56.Axis
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def vary (x : BoundarySpace) (j : Fin 57) (a : ℝ) : BoundarySpace :=
  x + a • PiLp.single 2 j 1

lemma vary_same (x : BoundarySpace) (j : Fin 57) (a : ℝ) :
    vary x j a j = x j + a := by
  simp only [vary,PiLp.add_apply,PiLp.smul_apply,PiLp.single_eq_same,smul_eq_mul,mul_one]

lemma vary_other (x : BoundarySpace) {j i : Fin 57} (h : i ≠ j) (a : ℝ) :
    vary x j a i = x i := by
  simp only [vary,PiLp.add_apply,PiLp.smul_apply,PiLp.single_eq_of_ne _ h,smul_zero,add_zero]

lemma vary_limit (x : BoundarySpace) (j : Fin 57) :
    Tendsto (vary x j) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
  have ht : Continuous (vary x j) := continuous_const.add (continuous_id.smul continuous_const)
  have h := (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  simpa only [vary,zero_smul,add_zero] using h

theorem approach_degree55 (S : AxisSeed) (x : BoundarySpace)
    (hx : x 56 = 0) (hy : x 55 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, avoidDecode (vary x 56 t) ∈ full56 := by
  have each : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin 57, 3 ≤ i.val → i.val ≤ 54 →
      |x i| * |t|^(55-i.val) ≤ (1/2^132)*|x 55|^(56-i.val) := by
    rw [Filter.eventually_all]
    intro i
    by_cases ok : 3 ≤ i.val ∧ i.val ≤ 54
    · have hl : Continuous (fun t : ℝ => |x i| * |t|^(55-i.val)) := by fun_prop
      have h0 : |x i| * |(0:ℝ)|^(55-i.val) < (1/2^132)*|x 55|^(56-i.val) := by
        rw [abs_zero,zero_pow (by omega : 55-i.val ≠ 0),mul_zero]
        have := abs_pos.mpr hy
        positivity
      exact ((hl.tendsto 0).eventually (gt_mem_nhds h0)).mono
        (fun _ h _ _ => le_of_lt h)
    · exact Eventually.of_forall (fun _ hi hj => (ok ⟨hi,hj⟩).elim)
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [each.filter_mono nhdsWithin_le_nhds,hn] with t h ht
  have ht' : vary x 56 t 56 = t := by rw [vary_same,hx,zero_add]
  have hy' : vary x 56 t 55 = x 55 := vary_other x (by decide) t
  refine boundary_input_of_axis_seed S _ (by rw [ht']; exact ht) (by rw [hy']; exact hy) ?_
  intro i hi hj
  rw [ht',hy',vary_other _ (show i ≠ 56 by omega)]
  exact h i hi hj

theorem drop_face (S : AxisSeed) (x : BoundarySpace) (hx : x 56 = 0) :
    x ∈ completed full56 := by
  have done : ∀ y : BoundarySpace, y 56 = 0 → y 55 ≠ 0 → y ∈ completed full56 :=
    fun y h k => mem_closure_of_tendsto (vary_limit y 56) (approach_degree55 S y h k)
  by_cases h : x 55 = 0
  · refine isClosed_closure.mem_of_tendsto (vary_limit x 55) ?_
    have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hn] with t ht
    apply done
    · rw [vary_other _ (show (56:Fin 57) ≠ 55 by decide),hx]
    · rw [vary_same,h,zero_add]
      exact ht
  · exact done x hx h

theorem leading_bound (S : AxisSeed) (x : BoundarySpace) :
    infDist x (completed full56) ≤ |x 56| := by
  have h := drop_face S (vary x 56 (-(x 56))) (by rw [vary_same,add_neg_cancel])
  refine (infDist_le_dist_of_mem h).trans ?_
  rw [dist_comm,dist_eq_norm,vary,add_sub_cancel_left,norm_smul,PiLp.norm_single]
  simp

theorem unit_coeff {x : BoundarySpace} (hx : ‖x‖ = 1) (i : Fin 57) : |x i| ≤ 1 := by
  rw [←Real.norm_eq_abs,←hx]
  exact PiLp.norm_apply_le x i

theorem ratios_of_next {x : BoundarySpace} (hx : ‖x‖ = 1)
    (h : 2^132 * |x 56| ≤ |x 55|^2) : smallRatios x := by
  let u := |x 56|
  let b := |x 55|
  have hu : 0 ≤ u := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hb1 : b ≤ 1 := unit_coeff hx 55
  have hv : u ≤ (1/2^132)*b^2 := by
    change 2^132 * u ≤ b^2 at h
    linarith only [h]
  have hu' : u ≤ b := by
    have h1 : b^2 ≤ b := by nlinarith only [hb,hb1]
    have h2 : 0 ≤ b^2 := sq_nonneg _
    linarith only [h1,h2,hv]
  intro i _ hj
  have hi := unit_coeff hx i
  have hpow := pow_le_pow_left₀ hu hu' (54-i.val)
  change |x i| * u^(55-i.val) ≤ (1/2^132) * b^(56-i.val)
  rw [show 55-i.val = 54-i.val+1 by omega,show 56-i.val = 54-i.val+2 by omega,
      pow_succ,pow_add]
  calc
    _ ≤ 1 * (b^(54-i.val) * ((1/2^132)*b^2)) :=
      mul_le_mul hi (mul_le_mul hpow hv hu (by positivity)) (by positivity) zero_le_one
    _ = _ := by ring

theorem next_bound (S : AxisSeed) {x : BoundarySpace} (hx : ‖x‖ = 1)
    (hd : 0 < infDist x (completed full56)) :
    |x 55| ≤ 2^66 * Real.sqrt |x 56| := by
  have ht := lt_of_lt_of_le hd (leading_bound S x)
  by_contra! big
  have hb := lt_trans (by positivity : (0:ℝ) < 2^66 * Real.sqrt |x 56|) big
  have hsq : (2^66 * Real.sqrt |x 56|)^2 ≤ |x 55|^2 :=
    pow_le_pow_left₀ (by positivity) big.le _
  rw [mul_pow,←pow_mul,Real.sq_sqrt ht.le] at hsq
  have ha := boundary_input_of_axis_seed S x (abs_pos.mp ht) (abs_pos.mp hb)
    (ratios_of_next hx hsq)
  exact hd.ne' (infDist_zero_of_mem (subset_closure (s:=lift full56) ha))

#print axioms approach_degree55
#print axioms drop_face
#print axioms leading_bound
#print axioms ratios_of_next
#print axioms next_bound
end
end Ch6Upper.Plane56.Axis
