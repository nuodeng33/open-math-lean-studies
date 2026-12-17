module

public import MAISSelectionRadialFlow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! A completely inactive initialization for the physical MAIS-O5 dynamics.
The gate chamber cannot be left in finite time: all parameters are exactly
multiplied by a strictly positive exponential along every selection. -/
open Set Filter Topology MeasureTheory MAIS.Decay MAIS.SelectionRadial
  MAIS.SelectionFace MAIS.SelectionEnergy MAIS.SelectionRadialFlow
open scoped Interval NNReal
namespace MAIS.SelectionAllOff
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p v : ℝ → E} {a b k : ℝ}

theorem linear_decay (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hv : ∀ᵐ t : ℝ, t ∈ Ioo a b → v t = k • p t)
    (hi : ∀ t ∈ Icc a b, (∫ u in a..t, v u) = p t - p a) :
    p b = Real.exp (k * (b-a)) • p a := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  have hi' (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ u in a..t, k • p u) = p t - p a := by
    rw [← hi t ht]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht.1]
    filter_upwards [hv,(Ioo_ae_eq_Ioc (μ:=volume) (a:=a) (b:=t)).mem_iff] with u hu he hut
    exact (hu ⟨hut.1,(he.mpr hut).2.trans_le ht.2⟩).symm
  have hpc (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt p (k • p t) t := by
    have hp' : ContinuousAt (fun u => k • p u) t :=
      ((continuousOn_const.smul (hp.mono Ioo_subset_Icc_self)).continuousAt
        (Ioo_mem_nhds ht.1 ht.2))
    have hC : ContinuousOn (fun u => k • p u) (Icc a t) :=
      continuousOn_const.smul (hp.mono (Icc_subset_Icc_right ht.2.le))
    have hi'' : IntervalIntegrable (fun u => k • p u) volume a t :=
      hC.intervalIntegrable_of_Icc ht.1.le
    have hM : StronglyMeasurableAtFilter (fun u => k • p u) (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun x hx => (continuousOn_const.smul (hp.mono Ioo_subset_Icc_self)).continuousAt
          (Ioo_mem_nhds hx.1 hx.2)) t ht
    have H := (intervalIntegral.integral_hasDerivAt_right hi'' hM hp').add_const (p a)
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [hi' u (Ioo_subset_Icc_self hu),sub_add_cancel]
  let y (t : ℝ) := Real.exp (-k*t) • p t
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt y 0 t := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-k*s)) (Real.exp (-k*t)*(-k)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-k)).exp
    refine (he.fun_smul (hpc t ht)).congr_deriv ?_
    rw [smul_smul,mul_neg,neg_smul,add_neg_cancel]
  obtain ⟨t₀,ht₀⟩ := (nonempty_Ioo.mpr hab')
  have hy : ContinuousOn y (Icc a b) := (by fun_prop : Continuous
    (fun s : ℝ => Real.exp (-k*s))).continuousOn.smul hp
  have close (t : ℝ) (ht : t ∈ Icc a b) : y t = y t₀ := by
    have eqOn : Set.EqOn y (fun _ => y t₀) (Ioo a b) := by
      intro u hu
      refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ hu ht₀
      intro t ht
      rw [(hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        ((isOpen_Ioo.uniqueDiffOn) t ht)]
      apply ContinuousLinearMap.ext
      intro x
      simp
    have hc := hy.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x:=y t₀))
    have hm : Ioo a b ⊆ Icc a b ∩ y ⁻¹' {y t₀} := fun u hu =>
      ⟨Ioo_subset_Icc_self hu,eqOn hu⟩
    have hmem : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab'.ne]
    exact (closure_minimal hm hc hmem).2
  have hh : y b = y a := (close b (right_mem_Icc.mpr hab)).trans (close a (left_mem_Icc.mpr hab)).symm
  have H := congrArg (fun z => Real.exp (k*b) • z) hh
  simp only [y,smul_smul,← Real.exp_add] at H
  rwa [show k*b + -k*b = 0 by ring,show k*b + -k*a = k*(b-a) by ring,Real.exp_zero,one_smul] at H
end

variable {I G : Type*} [Fintype I] [Fintype G] [Group G] {rate : ℝ}

def Off (p : Params I G) : Prop := ∀ i a b, gate p i a b < 0
def Negative (p : Params I G) : Prop :=
  (∀ i a, p.1 i a < 0) ∧ ∀ i b, p.2.1 i b < 0

omit [Fintype I] [Fintype G] [Group G] in
theorem negative_off {p : Params I G} (hp : Negative p) : Off p := by
  intro i a b
  exact add_neg (hp.1 i a) (hp.2 i b)

omit [Group G] in
theorem off_open : IsOpen {p : Params I G | Off p} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  have hc : Continuous (fun p : Params I G => gate p i a b) := by unfold gate; fun_prop
  exact hc.continuousAt.eventually (gt_mem_nhds (hp i a b))

omit [Fintype I] [Fintype G] [Group G] in
theorem off_scale {p : Params I G} (hp : Off p) {r : ℝ} (hr : 0 < r) : Off (r • p) := by
  intro i a b
  simpa [gate,smul_eq_mul,mul_add] using mul_neg_of_pos_of_neg hr (hp i a b)

omit [Group G] [Fintype G] in
theorem off_logits {p : Params I G} (hp : Off p) : rawLogits p = 0 := by
  funext a b c
  simp only [rawLogits,networkLogits,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h : p.1 i a + p.2.1 i b ≤ 0 := (hp i a b).le
  rw [max_eq_left h,mul_zero]

omit [Group G] in
theorem cov_scale (a : ℝ) (v : Params I G) :
    euclideanCovector (a • v) = a • euclideanCovector v := by
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.smul_apply,dot_coordinates,dot_coordinates]
  simp [smul_eq_mul,Finset.mul_sum,mul_add,mul_assoc]

omit [Group G] in
theorem cov_injective : Function.Injective (euclideanCovector (I:=I) (G:=G)) := by
  intro u v h
  have sub' (q : Params I G) : euclideanCovector (u-v) q = euclideanCovector u q - euclideanCovector v q := by
    simp only [dot_coordinates, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul,Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h' := sub' (u-v)
  rw [euclideanCovector_apply_self,h,sub_self] at h'
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    have he := norm_sq_le_normSq (u-v)
    rw [h'] at he
    nlinarith [norm_nonneg (u-v)]))

theorem off_velocity {p v : Params I G} (hp : Off p)
    (hv : -euclideanCovector v ∈ clarke rate p) : v = (-2*rate) • p := by
  let b : GateMask I G := fun _ _ _ => false
  have hb : ClosedAt b p := fun i a c => by
    change gate p i a c ≤ 0
    exact (hp i a c).le
  have hf : frozenObjective rate b = fun q => tableMean
      (fun a c : G => crossEntropy (0 : G → ℝ) (a*c)) + rate * normSq q := by
    funext q
    have hz (a c : G) : frozenLogits b q a c = 0 := by
      funext j; simp [frozenLogits,b]
    simp only [frozenObjective,hz]
  apply cov_injective
  apply ContinuousLinearMap.ext
  intro d
  have ht : Tangent p d := fun i a c h => ((hp i a c).ne h).elim
  have he := clarke_apply_tangent rate b p d hb ht hv
  let P (t : ℝ) := p + t • d
  have hx : HasDerivAt P d 0 := by
    convert (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id' (0:ℝ)).smul_const d) using 1
    simp
  have hc : HasDerivAt (fun t => frozenObjective rate b (P t))
      (fderiv ℝ (frozenObjective rate b) p d) 0 := by
    have hP0 : P 0 = p := by simp [P]
    simpa only [hP0, Function.comp_def] using
      (((smooth_frozenObjective rate b).differentiable one_ne_zero (P 0)).hasFDerivAt.comp_hasDerivAt 0 hx)
  rw [hf] at hc
  have he' := hc.unique (((hasDerivAt_normSq hx).const_mul rate).const_add
    (tableMean (fun a c : G => crossEntropy (0 : G → ℝ) (a*c))))
  have hP : P 0 = p := by simp [P]
  rw [hP] at he'
  rw [ContinuousLinearMap.neg_apply,hf,he'] at he
  rw [cov_scale,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have heq : euclideanCovector d p = euclideanCovector p d := by
    simp only [dot_coordinates,mul_comm]
  rw [heq] at he
  nlinarith only [he]

theorem pure_decay {p v : ℝ → Params I G} (h0 : Off (p 0))
    (hp : ContinuousOn p (Ici 0))
    (hflow : ∀ᵐ t : ℝ, 0 < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hi : ∀ t : ℝ, 0 ≤ t → (∫ u in 0..t, v u) = p t - p 0)
    {T : ℝ} (hT : 0 ≤ T) :
    p T = Real.exp (-2*rate*T) • p 0 ∧ rawLogits (p T) = 0 := by
  have hsafe : ∀ t : ℝ, 0 ≤ t → Off (p t) := by
    intro B hB
    by_contra hb
    let S := Icc 0 B ∩ p ⁻¹' {q | Off q}ᶜ
    have hS : IsClosed S := (hp.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc off_open.isClosed_compl
    have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hS inter_subset_left
    obtain ⟨b,hb',hmin⟩ := hc.exists_isMinOn ⟨B,⟨hB,le_rfl⟩,hb⟩ continuousOn_id
    have hs (t : ℝ) (ht : t ∈ Ioo 0 b) : Off (p t) := by
      by_contra h
      exact ht.2.not_ge (hmin (show t ∈ S from ⟨⟨ht.1.le,ht.2.le.trans hb'.1.2⟩,h⟩))
    have he := linear_decay (k:=(-2*rate)) hb'.1.1 (hp.mono Icc_subset_Ici_self)
      (show ∀ᵐ t : ℝ, t ∈ Ioo 0 b → v t = (-2*rate) • p t from
        hflow.mono fun t ht h => off_velocity (hs t h) (ht h.1))
      (fun t ht => hi t ht.1)
    apply hb'.2
    rw [he]
    exact off_scale h0 (Real.exp_pos _)
  have eq := linear_decay (k:=(-2*rate)) hT (hp.mono Icc_subset_Ici_self)
    (show ∀ᵐ t : ℝ, t ∈ Ioo 0 T → v t = (-2*rate) • p t from
      hflow.mono fun t ht h => off_velocity (hsafe t h.1.le) (ht h.1))
    (fun t ht => hi t ht.1)
  exact ⟨by simpa only [sub_zero] using eq,off_logits (hsafe T hT)⟩

end
end MAIS.SelectionAllOff
#print axioms MAIS.SelectionAllOff.pure_decay
