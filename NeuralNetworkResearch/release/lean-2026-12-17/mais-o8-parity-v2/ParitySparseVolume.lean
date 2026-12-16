import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import ParitySparseCode
import Mathlib.MeasureTheory.Function.Jacobian
/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

open MeasureTheory Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ] {b : Set E} {F : Bool → E → E}
  {β : ℝ} {n : ℕ}

def stay (F : Bool → E → E) (b : Set E) : ∀ n, (Fin n → Bool) → Set E
  | 0,_ => b
  | n+1,w => b ∩ F (w 0) ⁻¹' stay F b n (fun i => w i.succ)

theorem word_bound (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hβ : 1 < β) (hm : MeasurableSet b)
    (hd : ∀ i, Differentiable ℝ (F i))
    (hi : ∀ i, InjOn (F i) b)
    (hA : ∀ i, ∀ x ∈ b, β ≤ |(fderiv ℝ (F i) x).det|)
    (w : Fin n → Bool) :
    MeasurableSet (stay F b n w) ∧
    μ (stay F b n w) ≤ ENNReal.ofReal (β⁻¹ ^ n) * μ b := by
  have hb := zero_lt_one.trans hβ
  induction n with
  | zero => simpa [stay] using hm
  | succ n ih =>
    let a := F (w 0)
    let T := stay F b n (fun i => w i.succ)
    let D := b ∩ a ⁻¹' T
    obtain ⟨hT,hbnd⟩ := ih (fun i => w i.succ)
    have hD : MeasurableSet D := hm.inter (hT.preimage (hd _).continuous.measurable)
    have hin : InjOn a D := (hi _).mono Set.inter_subset_left
    have him : a '' D ⊆ T := image_subset_iff.mpr Set.inter_subset_right
    have hh : ENNReal.ofReal β * μ D ≤ μ T := by
      refine le_trans ?_ (measure_mono him)
      rw [←lintegral_abs_det_fderiv_eq_addHaar_image μ hD
        (fun x _ => ((hd (w 0) x).hasFDerivAt).hasFDerivWithinAt) hin,
        ←setLIntegral_const]
      exact setLIntegral_mono' hD (fun x hx => ENNReal.ofReal_le_ofReal (hA _ x hx.1))
    refine ⟨hD,?_⟩
    rw [pow_succ',ENNReal.ofReal_mul (by positivity),mul_assoc]
    refine le_trans ?_ (mul_le_mul_left' (hh.trans hbnd) (ENNReal.ofReal β⁻¹))
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hb.ne',
      ENNReal.ofReal_one,one_mul]
    exact le_rfl

#print axioms word_bound
end MAIS.CoinLine.Parity.Sparse

/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

open MeasureTheory Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ] {b : Set E} {F : Bool → E → E}
  {β : ℝ} {n : ℕ}

def trapped (F : Bool → E → E) (b : Set E) : Set E :=
  {x | ∃ s : ℕ → Bool, Rare s ∧ ∃ z : ℕ → E, z 0 = x ∧
        (∀ i, z i ∈ b) ∧ ∀ i, z (i+1) = F (s i) (z i)}

theorem shadow (F : Bool → E → E) (b : Set E)
    {s : ℕ → Bool} {z : ℕ → E} (hb : ∀ i, z i ∈ b)
    (hs : ∀ i, z (i+1) = F (s i) (z i)) (m n : ℕ) :
    z m ∈ stay F b n (fun i => s (m+i.val)) := by
  induction n generalizing m with
  | zero => exact hb m
  | succ n ih =>
    refine ⟨hb m,?_⟩
    change F (s (m+0)) (z m) ∈ stay F b n (fun i => s (m+(i.val+1)))
    rw [Nat.add_zero,←hs]
    convert ih (m+1) using 3
    congr 1
    omega

theorem null_trapped (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hβ : 1 < β) (hm : MeasurableSet b) (hfin : μ b ≠ ⊤)
    (hd : ∀ i, Differentiable ℝ (F i))
    (hi : ∀ i, InjOn (F i) b)
    (hA : ∀ i, ∀ x ∈ b, β ≤ |(fderiv ℝ (F i) x).det|) :
    μ (trapped F b) = 0 := by
  obtain ⟨t,ht,ht'⟩ := exists_between hβ
  have hb := zero_lt_one.trans hβ
  have ht0 := zero_lt_one.trans ht
  obtain ⟨K,hK,hc⟩ := entropy ht
  let V := fun n => ⋃ w ∈ small (K*n) n, stay F b (K*n) w
  have cost (n : ℕ) :
      μ (V n) ≤ ENNReal.ofReal (((t/β)^K)^n*(μ b).toReal) := by
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine le_trans (sum_le_sum fun w _ => (word_bound μ hβ hm hd hi hA w).2) ?_
    rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ ((t/β)^K)^n),
        ENNReal.ofReal_toReal hfin]
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    rw [←pow_mul,div_eq_mul_inv,mul_pow]
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  have hbound : t/β < 1 := (div_lt_one hb).mpr ht'
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤(t/β)^K)
      (pow_lt_one₀ (by positivity) hbound hK.ne')).mul_const (μ b).toReal
  have hn : μ (⋃ N : ℕ, ⋂ n ≥ N, V n) = 0 := by
    apply measure_iUnion_null_iff.mpr
    intro N
    refine nonpos_iff_eq_zero.mp ?_
    have he := ENNReal.tendsto_ofReal htend
    rw [zero_mul, ENNReal.ofReal_zero] at he
    exact ge_of_tendsto he ((eventually_ge_atTop N).mono fun n hn =>
      (measure_mono (iInter₂_subset n hn)).trans (cost n))
  refine measure_mono_null ?_ hn
  rintro _ ⟨s,hs,z,rfl,hz,he⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs K hK)
  refine mem_iUnion.mpr ⟨N,mem_iInter₂.mpr fun n hn =>
    mem_iUnion₂.mpr ⟨_,hN n hn,?_⟩⟩
  simpa only [Nat.zero_add] using shadow F b hz he 0 (K*n)

#print axioms null_trapped
end MAIS.CoinLine.Parity.Sparse

/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

open MeasureTheory Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ] {b : Set E} {F : Bool → E → E}
  {β : ℝ} {n : ℕ}


theorem one_local {f : E → E} {z : E} (hd : ContDiff ℝ 1 f)
    (ha : 1 < |(fderiv ℝ f z).det|) :
    ∃ β : ℝ, 1 < β ∧ ∃ U ∈ 𝓝 z, InjOn f U ∧ ∀ x ∈ U, β ≤ |(fderiv ℝ f x).det| := by
  letI := FiniteDimensional.complete ℝ E
  let A := fderiv ℝ f z
  have hn : A.toLinearMap.det ≠ 0 := abs_pos.mp (zero_lt_one.trans ha)
  let B := (A.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  have h : HasStrictFDerivAt f (B : E →L[ℝ] E) z := hd.hasStrictFDerivAt le_rfl
  let e := h.toOpenPartialHomeomorph f
  obtain ⟨t,ht,ht'⟩ := exists_between ha
  have hh : Continuous (fun x => |(fderiv ℝ f x).det|) :=
    (ContinuousLinearMap.continuous_det.comp (hd.continuous_fderiv le_rfl)).abs
  exact ⟨t,ht,e.source ∩ {x | t < |(fderiv ℝ f x).det|},
    inter_mem (e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source)
      ((hh.tendsto z) (lt_mem_nhds ht')),
    e.injOn.mono Set.inter_subset_left,fun _ hx => le_of_lt hx.2⟩

theorem local_null (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {z : E} (hd : ∀ i, ContDiff ℝ 1 (F i))
    (ha : ∀ i, 1 < |(fderiv ℝ (F i) z).det|) :
    ∃ U ∈ 𝓝 z, μ (trapped F U) = 0 := by
  letI := FiniteDimensional.proper ℝ E
  choose t ht V hV hi hA using fun i => one_local (hd i) (ha i)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hV false) (hV true))
  have hs (i : Bool) : ball z ε ⊆ V i := by
    cases i
    · exact hb.trans Set.inter_subset_left
    · exact hb.trans Set.inter_subset_right
  refine ⟨_,ball_mem_nhds z hε,null_trapped μ (lt_min (ht false) (ht true))
    measurableSet_ball measure_ball_lt_top.ne
    (fun i => (hd i).differentiable le_rfl)
    (fun i => (hi i).mono (hs i)) (fun i x hx => le_trans ?_ (hA i x (hs i hx)))⟩
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem avoid {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {X : ℕ → Ω → E}
    (hX : ∀ n, AEMeasurable (X n) ν) (hac : ∀ n, ν.map (X n) ≪ μ)
    (hd : ∀ i, ContDiff ℝ 1 (F i)) :
    ∀ᵐ ω ∂ν, ∀ z : E, Tendsto (fun n => X n ω) atTop (𝓝 z) →
      (∀ i, 1 < |(fderiv ℝ (F i) z).det|) →
      ¬ ∃ s : ℕ → Bool, (∀ N, Rare (fun n => s (N+n))) ∧
        ∀ᶠ n in atTop, X (n+1) ω = F (s n) (X n ω) := by
  letI := FiniteDimensional.proper ℝ E
  let S := {z | ∀ i, 1 < |(fderiv ℝ (F i) z).det|}
  choose V hV hv using fun z : S => local_null μ hd z.property
  obtain ⟨t,hct,hcover⟩ := (HereditarilyLindelof_LindelofSets S).elim_countable_subcover
    (fun z : S => interior (V z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨z,hz⟩)⟩)
  have hn : ν (⋃ a ∈ t, ⋃ n : ℕ, (X n) ⁻¹' trapped F (V a)) = 0 := by
    apply (measure_biUnion_null_iff hct).mpr
    intro a _
    apply measure_iUnion_null_iff.mpr
    intro n
    exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply (hX n) _).trans_eq (hac n (hv a)))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with ω hω
  rintro z ht hz ⟨s,hs,hf⟩
  obtain ⟨a,hat,ha⟩ := mem_iUnion₂.mp (hcover hz)
  have he : ∀ᶠ n in atTop, X n ω ∈ V a := ht (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hf)
  exact hω (mem_iUnion₂.mpr ⟨a,hat,mem_iUnion.mpr ⟨N,_,hs N,fun i => X (N+i) ω,
    rfl,fun i => (hN _ (Nat.le_add_right N i)).1,fun i => (hN _ (Nat.le_add_right N i)).2⟩⟩)

#print axioms avoid
end MAIS.CoinLine.Parity.Sparse
