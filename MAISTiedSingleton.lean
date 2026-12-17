module

public import MAISPairTent

@[expose] public section

/-! Uniform singleton localization under the original product probability law. -/
open Set MeasureTheory Filter
open scoped Interval Topology
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {s : ℝ} {m n : ℕ}

private theorem coordinateLaw_probability {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsProbabilityMeasure (coordinateLaw s) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hs')]
  norm_num


private theorem integral_coordinateLaw {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂coordinateLaw s) = s * f 0 + (1 - s) * (∫ x in 0..1, f x) := by
  have h0 : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hU : Integrable f (volume.restrict (Icc 0 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [coordinateLaw, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
    (hU.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (sub_nonneg.mpr hs')]
  rfl



def solo (i : Fin m) (t : ℝ) : Fin m → ℝ := fun j => if i=j then t else 0
theorem solo_cont (i : Fin m) : Continuous (solo i) := by
  apply continuous_pi
  intro j
  unfold solo
  split <;> fun_prop

theorem input_zero (m : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (inputLaw m s).real {0} = s^m := by
  letI := coordinateLaw_probability hs hs'
  have h : coordinateLaw s {0} = ENNReal.ofReal s := by
    simp [coordinateLaw]
  have hz : ({0} : Set (Fin m → ℝ)) = Set.univ.pi (fun _ => {(0:ℝ)}) := by
    ext x
    simp [Set.mem_pi,funext_iff]
  rw [measureReal_def,hz,inputLaw,Measure.pi_pi]
  simp [h,ENNReal.toReal_ofReal hs]

theorem single {f : (Fin m → ℝ) → ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (i : Fin m) :
    (1-s)*s^(m-1)*(∫ t in (0:ℝ)..1, f (solo i t)) ≤ ∫ x, f x ∂inputLaw m s := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    letI := coordinateLaw_probability hs hs'
    letI : IsProbabilityMeasure (inputLaw n s) := by unfold inputLaw; infer_instance
    let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    have hp : MeasurePreserving eqv ((coordinateLaw s).prod (inputLaw n s))
        (inputLaw (n + 1) s) :=
      (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw s) i).symm _
    have hint : Integrable (fun z => f (eqv z)) ((coordinateLaw s).prod (inputLaw n s)) :=
      (hp.integrable_comp_emb eqv.measurableEmbedding).2 (input_integrable hs hs' hf)
    let g := fun y : Fin n → ℝ => ∫ t, f (Fin.insertNth i t y) ∂coordinateLaw s
    have hg : Integrable g (inputLaw n s) := hint.integral_prod_right
    have hl := setIntegral_le_integral (s := {(0 : Fin n → ℝ)}) hg (Eventually.of_forall
      (fun y => integral_nonneg (fun t => hn (Fin.insertNth i t y))))
    rw [integral_singleton, input_zero _ hs hs', smul_eq_mul] at hl
    have hform : g 0 = ∫ t, f (solo i t) ∂coordinateLaw s := by
      unfold g
      apply integral_congr_ae
      filter_upwards with t
      congr 1
      rw [Fin.insertNth_eq_iff]
      constructor
      · simp [solo]
      · funext j
        simp [Fin.removeNth,solo,Ne.symm (Fin.succAbove_ne i j)]
    rw [hform,integral_coordinateLaw hs hs' (f := fun t => f (solo i t)) (hf.comp (solo_cont i))] at hl
    rw [(hp.integral_comp' f).symm,integral_prod_symm _ hint]
    refine le_trans ?_ hl
    rw [Nat.add_sub_cancel]
    have ht := mul_nonneg (pow_nonneg hs n) (mul_nonneg hs (hn (solo i 0)))
    linarith only [ht]

structure High (m n : ℕ) (s : ℝ) : Prop where
  lo : 1/2 < s
  hi : s < 1
  tight : 1-s < 1/8192
  small : (n:ℝ)*(1-s)/3 < s^(m-1)/1000000000000

theorem eventual_high (m n : ℕ) : ∀ᶠ s in 𝓝[<] (1:ℝ), High m n s := by
  have hl : ∀ᶠ s in 𝓝 (1:ℝ), (n:ℝ)*(1-s)/3 < s^(m-1)/1000000000000 := by
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show 8191/8192 < (1:ℝ) by norm_num))]
    with s hs hn hs'
  exact ⟨by linarith [mem_Ioi.mp hs'],mem_Iio.mp hs,by linarith [mem_Ioi.mp hs'],hn⟩

theorem single_err (h : High m n s) (W : Mat m n) (b : Fin m → ℝ)
    (hL : loss s W b ≤ n*(1-s)^2/3) (i j : Fin m) :
    (∫ t in (0:ℝ)..1, err W b (solo i t) j) < 1/1000000000000 := by
  have hs : 0 < s := by linarith [h.lo]
  have hq := sub_pos.mpr h.hi
  have hi := single hs.le h.hi.le (err_cont W b j) (fun _ => sq_nonneg _) i
  have hr : (∫ x, err W b x j ∂inputLaw m s) ≤ loss s W b := by
    rw [loss_eq_sum hs.le h.hi.le]
    exact Finset.single_le_sum (f := risk s W b)
      (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ j)
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hq.le (pow_nonneg hs.le (m-1)))
  refine (hi.trans (hr.trans hL)).trans_lt ?_
  linarith only [mul_lt_mul_of_pos_left h.small hq]

def U (A b : ℝ) : ℝ := ∫ t in (0:ℝ)..1, cost t (A*t+b)

theorem U_tiny {A b : ℝ} (hA : 0 ≤ A) (hu : U A b < 1/1000000000000) :
    (3/4:ℝ)^2 ≤ A ∧ -1/16384 ≤ b := by
  have hc : Continuous (fun t => cost t (A*t+b)) := by unfold cost relu; fun_prop
  unfold U at hu
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)] at hu
  have hn (u v : ℝ) (huv : u ≤ v) : 0 ≤ ∫ t in u..v, cost t (A*t+b) :=
    intervalIntegral.integral_nonneg_of_forall huv (fun _ => sq_nonneg _)
  rcases le_or_gt 0 (A*(1/2)+b) with h | h
  · have he : (∫ x in (1/2:ℝ)..1, cost x (A*x+b)) = ∫ x in (1/2:ℝ)..1, ((A-1)*x+b)^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)] at hx
      have h₀ : 0 ≤ A*x+b := by linarith [mul_le_mul_of_nonneg_left hx.1 hA]
      simp only [cost,relu,max_eq_right h₀]
      ring
    rw [he] at hu
    have he' := tail_bound (A-1) b
    have hsmall : (A-1)^2+b^2 < (1/16384:ℝ)^2 := by
      linarith only [he',hu,hn 0 (1/2) (by norm_num)]
    constructor
    · nlinarith [sq_nonneg b]
    · nlinarith [sq_nonneg (A-1)]
  · have he : (∫ x in (0:ℝ)..1/2, cost x (A*x+b)) = ∫ x in (0:ℝ)..1/2, x^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
      have h₀ : A*x+b ≤ 0 := by linarith [mul_le_mul_of_nonneg_left hx.2 hA]
      simp only [cost,relu,max_eq_left h₀,sub_zero]
    rw [he,integral_pow] at hu
    norm_num at hu
    linarith [hn (1/2) 1 (by norm_num)]

#print axioms U_tiny
#print axioms single_err

def Owns (W : Mat m n) (j : Fin n) (i : Fin m) : Prop :=
  ∀ k, k ≠ j → W k i = 0

theorem owns_exists (hn : 0 < n) {W : Mat m n} (hW : Sparse W) (i : Fin m) :
    ∃ j, Owns W j i := by
  by_cases h : ∃ j, W j i ≠ 0
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,fun k hk => Classical.byContradiction (fun h' => hk (hW i k j h' hj))⟩
  · exact ⟨⟨0,hn⟩,fun k _ => Classical.byContradiction fun h' => h ⟨k,h'⟩⟩

variable {W : Mat m n} {b : Fin m → ℝ} {i j : Fin m} {l : Fin n}

theorem solo_error (hj : Owns W l j) (i : Fin m) (t : ℝ) (b : Fin m → ℝ) :
    err W b (solo i t) j = cost (if i=j then t else 0) (W l j * W l i*t+b j) := by
  unfold err output
  rw [Finset.sum_eq_single l]
  · simp [mid,solo,cost, ← mul_assoc]
  · intro k _ hk
    rw [hj k hk,zero_mul]
  · simp

theorem localize (h : High m n s) (hL : loss s W b ≤ n*(1-s)^2/3) (hj : Owns W l j) :
    (3/4:ℝ)^2 ≤ W l j ^ 2 ∧ -1/16384 ≤ b j := by
  apply U_tiny (sq_nonneg _)
  have h₁ := single_err h W b hL j j
  simp_rw [solo_error hj, if_true,← pow_two] at h₁
  exact h₁

theorem avoid (h : High m n s) (hL : loss s W b ≤ n*(1-s)^2/3) (hj : Owns W l j)
    (hij : i ≠ j) : W l j * W l i < W l j ^ 2 := by
  by_contra! hbad
  have hi := single_err h W b hL i j
  have hj' := single_err h W b hL j j
  have hh : (∫ t in (0:ℝ)..1, t^2/2) ≤ (∫ t in (0:ℝ)..1, err W b (solo i t) j) +
      ∫ t in (0:ℝ)..1, err W b (solo j t) j := by
    have hc (k : Fin m) : Continuous (fun x => err W b (solo k x) j) :=
      (err_cont W b j).comp (solo_cont k)
    rw [← intervalIntegral.integral_add ((hc i).intervalIntegrable 0 1)
      ((hc j).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (((hc i).add (hc j)).intervalIntegrable 0 1) ?_
    intro x hx
    simp only [solo_error hj, if_neg hij,if_true,← pow_two,cost,zero_sub,neg_sq]
    have hs : relu (W l j^2*x+b j) ≤ relu (W l j*W l i*x+b j) := by
      exact max_le_max le_rfl (add_le_add_left (mul_le_mul_of_nonneg_right hbad hx.1) _)
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ relu (W l j^2*x+b j) from le_max_left _ _) hs 2,
      sq_nonneg (x-2*relu (W l j^2*x+b j))]
  rw [intervalIntegral.integral_div,integral_pow] at hh
  norm_num at hh
  linarith only [hh,hi,hj']

#print axioms localize
#print axioms avoid

end
end MAIS.AlignmentFrontier.Tied.Pair
