import O92Trap
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Compactness.Lindelof

/-! # MAIS-O92: pull back null traps along continuous trajectories
On each compact ball a backward Lipschitz bound holds for trajectories
remaining in the ball. We need no global solution map or measurable choice
of trajectories: the exceptional set quantifies over all such paths. -/
open MeasureTheory Filter Topology Metric Set Real Module
open scoped RealInnerProductSpace ENNReal NNReal
namespace O92.Avoid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : E → E} {x y : ℝ → E} {a : ℝ}

theorem reverse_bound (hx : Path F x) (hy : Path F y) (ha : 0 ≤ a)
    {S : Set E} {K : ℝ≥0} (hl : LipschitzOnWith K F S)
    (hb : ∀ t ∈ Icc 0 a, x t ∈ S) (hc : ∀ t ∈ Icc 0 a, y t ∈ S) :
    dist (x 0) (y 0) ≤ exp (K*a) * dist (x a) (y a) := by
  let B := ContinuousLinearMap.id ℝ E
  have hi : sym B := fun _ _ => rfl
  have hq (t : ℝ) (ht : t ∈ Ioo 0 a) :
      (-K:ℝ) * energy B (x t-y t) ≤ ⟪B (x t-y t), F (x t)-F (y t)⟫ := by
    have h := hl.dist_le_mul _ (hb t (Ioo_subset_Icc_self ht)) _ (hc t (Ioo_subset_Icc_self ht))
    rw [dist_eq_norm,dist_eq_norm] at h
    have hn := real_inner_le_norm (x t-y t) (-(F (x t)-F (y t)))
    rw [norm_neg,inner_neg_right] at hn
    change (-K:ℝ) * ⟪x t-y t,x t-y t⟫ ≤ ⟪x t-y t,F (x t)-F (y t)⟫
    rw [real_inner_self_eq_norm_sq]
    linarith only [hn,mul_le_mul_of_nonneg_left h (norm_nonneg (x t-y t))]
  have h := propagate hx hy le_rfl ha B hi (-K) hq
  simp only [energy,B,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,mul_zero,
    exp_zero,one_mul] at h
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
  rw [mul_pow, sq (exp _), ← exp_add,show (K:ℝ)*a + K*a = -2*(-(K:ℝ))*a by ring]
  exact h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def pulled (F : E → E) (a R : ℝ) (N : Set E) : Set E :=
  {p | ∃ x, Path F x ∧ x 0 = p ∧ x a ∈ N ∧ ∀ t ∈ Icc 0 a, x t ∈ closedBall 0 R}

abbrev H (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] := (Measure.hausdorffMeasure (finrank ℝ E) : Measure E)

theorem pull_null (hf : ContDiff ℝ 1 F) (ha : 0 ≤ a) (R : ℝ)
    {N : Set E} (hn : H E N = 0) : H E (pulled F a R N) = 0 := by
  classical
  letI := FiniteDimensional.proper ℝ E
  let S := closedBall (0:E) R
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:E) R).bddAbove_image
    (hf.continuous_fderiv le_rfl).nnnorm.continuousOn
  have hl : LipschitzOnWith K F S := Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hf.differentiable le_rfl x) (fun x hx => hK (mem_image_of_mem _ hx))
    (convex_closedBall _ _)
  let V := {q : E | q ∈ N ∧ ∃ x, Path F x ∧ x a = q ∧ ∀ t ∈ Icc 0 a, x t ∈ S}
  let f (q : E) := if h : q ∈ V then Classical.choose h.2 else (fun _ : ℝ => (0:E))
  have he (q : E) (hq : q ∈ V) :
      Path F (f q) ∧ (f q) a = q ∧ ∀ t ∈ Icc 0 a, f q t ∈ S := by
    rw [show f q = Classical.choose hq.2 by simp [f,hq]]
    exact Classical.choose_spec hq.2
  let P (q : E) := f q 0
  have hp : LipschitzOnWith ⟨exp (K*a),(exp_pos _).le⟩ P V := by
    refine LipschitzOnWith.of_dist_le_mul fun q hq w hw => ?_
    have hq' := he q hq
    have hw' := he w hw
    have hr := reverse_bound hq'.1 hw'.1 ha hl hq'.2.2 hw'.2.2
    rw [hq'.2.1,hw'.2.1] at hr
    exact hr
  have hv : H E V = 0 := measure_mono_null (fun _ h => h.1) hn
  have hi : H E (P '' V) = 0 := by
    have hi := hp.hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E))
    unfold H at *
    rw [hv,mul_zero] at hi
    exact nonpos_iff_eq_zero.mp hi
  apply measure_mono_null _ hi
  rintro _ ⟨x,hx,rfl,hxn,hxb⟩
  have hq : x a ∈ V := ⟨hxn,x,hx,rfl,hxb⟩
  have hq' := he (x a) hq
  refine ⟨x a,hq,?_⟩
  have hr := reverse_bound hq'.1 hx ha hl hq'.2.2 hxb
  rw [hq'.2.1,dist_self,mul_zero] at hr
  exact dist_le_zero.mp hr

def exceptional (F : E → E) : Set E :=
  {p | ∃ x, Path F x ∧ x 0 = p ∧ ∃ z, Expands F z ∧ Tendsto x atTop (𝓝 z)}

theorem avoid (hf : ContDiff ℝ 1 F) : H E (exceptional F) = 0 := by
  letI := FiniteDimensional.proper ℝ E
  let S := {z | Expands F z}
  have h (z : S) : ∃ U ∈ 𝓝 z.val, ∀ a : ℝ, 0 ≤ a → H E (trapped F U a) = 0 :=
    local_null (H E) z.property
  choose U hu ht using h
  obtain ⟨T,hT,hcover⟩ := (HereditarilyLindelof_LindelofSets S).elim_countable_subcover
    (fun z : S => interior (U z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨z,hz⟩)⟩)
  have hn : H E (⋃ z ∈ T, ⋃ n : ℕ, ⋃ m : ℕ, pulled F n m (trapped F (U z) n)) = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro z _
    apply measure_iUnion_null_iff.mpr
    intro n
    apply measure_iUnion_null_iff.mpr
    intro m
    exact pull_null hf (Nat.cast_nonneg _) m (ht z n (Nat.cast_nonneg _))
  apply measure_mono_null _ hn
  rintro _ ⟨x,hx,rfl,z,hz,hlim⟩
  obtain ⟨w,hw,hu'⟩ := mem_iUnion₂.mp (hcover hz)
  have he : ∀ᶠ t in atTop, x t ∈ U w := hlim (mem_interior_iff_mem_nhds.mp hu')
  obtain ⟨t,ht⟩ := eventually_atTop.mp he
  obtain ⟨n,hn⟩ := exists_nat_ge t
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=n)).bddAbove_image
    (hx.1.norm.mono Icc_subset_Ici_self)
  obtain ⟨m,hm⟩ := exists_nat_ge R
  refine mem_iUnion₂.mpr ⟨w,hw,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨m,x,hx,rfl,
    ⟨x,hx,rfl,fun s hs => ht s (hn.trans hs)⟩,?_⟩⟩⟩
  intro r hr
  rw [mem_closedBall,dist_zero_right]
  exact (hR (mem_image_of_mem _ hr)).trans hm

end
end O92.Avoid

#print axioms O92.Avoid.avoid
