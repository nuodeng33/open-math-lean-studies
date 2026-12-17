module

public import MAISDecayRadial
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Integral solutions of the Clarke inclusion. Absolute continuity is expressed
in its L¹-primitive form, coordinate by coordinate. No pointwise differentiability,
energy chain rule or radial estimate is assumed in the definition. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology MeasureTheory Set

/-- Coordinatewise integral formulation of a locally absolutely continuous
curve on [0,∞), with locally integrable velocity v. -/
structure IntegralCurve (x v : ℝ → ℝ) : Prop where
  cont : ContinuousOn x (Ici 0)
  int : ∀ b, 0 ≤ b → IntegrableOn v (Icc 0 b)
  inc : ∀ a b, 0 ≤ a → a ≤ b → x b - x a = ∫ t in Ioc a b, v t

/-- Fubini on the triangle s ≤ t gives the squared-coordinate chain rule
directly for L¹ velocities; the diagonal has zero Lebesgue measure. -/
theorem IntegralCurve.square {x v : ℝ → ℝ} (h : IntegralCurve x v) {b : ℝ} (hb : 0 ≤ b) :
    x b ^ 2 - x 0 ^ 2 = 2 * ∫ t in Ioc 0 b, v t * x t := by
  let μ := volume.restrict (Ioc 0 b)
  have hv : Integrable v μ := (h.int b hb).mono_set Ioc_subset_Icc_self
  have hx : Integrable (fun t => v t * x t) μ :=
    ((h.int b hb).mul_continuousOn (h.cont.mono Icc_subset_Ici_self)
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  let T := {z : ℝ × ℝ | z.2 ≤ z.1}
  let f := fun t s => if s ≤ t then v t * v s else 0
  have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hm : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
    exact (hv.mul_prod hv).indicator hm
  have l : (fun t => ∫ s, f t s ∂μ) =ᵐ[μ] (fun t => v t * x t - v t * x 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (∫ s, (Iic t).indicator (fun s => v t * v s) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic, integral_const_mul]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
      inf_eq_right.mpr ht.2, ← h.inc 0 t le_rfl ht.1.le, mul_sub]
  have r : (fun s => ∫ t, f t s ∂μ) =ᵐ[μ] (fun s => v s * x b - v s * x s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (∫ t, (Ici s).indicator (fun t => v t * v s) t ∂μ) = _
    rw [integral_indicator measurableSet_Ici, integral_mul_const,
      setIntegral_congr_set (Ioi_ae_eq_Ici (μ := μ)).symm]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      sup_eq_right.mpr hs.1.le, ← h.inc s b hs.1.le hs.2, mul_comm, mul_sub]
  have hswap := integral_integral_swap (f := f) hf
  rw [integral_congr_ae l, integral_congr_ae r, integral_sub hx (hv.mul_const _),
    integral_sub (hv.mul_const _) hx, integral_mul_const, integral_mul_const] at hswap
  unfold μ at hswap
  rw [← h.inc 0 b le_rfl hb] at hswap
  linarith only [hswap]

private structure Balance (b : ℝ) (q v : ℝ → ℝ) : Prop where
  int : IntegrableOn v (Ioc 0 b)
  change : q b - q 0 = 2 * ∫ t in Ioc 0 b, v t

private theorem Balance.sum {b : ℝ} {J : Type*} [Fintype J] {q v : J → ℝ → ℝ}
    (h : ∀ i, Balance b (q i) (v i)) :
    Balance b (fun t => ∑ i, q i t) (fun t => ∑ i, v i t) := by
  constructor
  · exact integrable_finsetSum _ fun i _ => (h i).int
  · rw [integral_finsetSum _ (fun i _ => (h i).int), Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).change)

private theorem Balance.add {b : ℝ} {q v q' v' : ℝ → ℝ}
    (h : Balance b q v) (h' : Balance b q' v') :
    Balance b (fun t => q t + q' t) (fun t => v t + v' t) := by
  refine ⟨h.int.add h'.int, ?_⟩
  rw [integral_add h.int h'.int]
  linarith only [h.change, h'.change]

private theorem IntegralCurve.balance {x v : ℝ → ℝ} (h : IntegralCurve x v)
    {b : ℝ} (hb : 0 ≤ b) : Balance b (fun t => x t ^ 2) (fun t => v t * x t) :=
  ⟨((h.int b hb).mul_continuousOn (h.cont.mono Icc_subset_Ici_self)
    isCompact_Icc).mono_set Ioc_subset_Icc_self, h.square hb⟩

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

/-- Euclidean pairing in the paper's actual coordinates with counting measure,
not the maximum norm on Lean's product/Pi types. -/
def parameterPair (x y : Weights ι G) :=
  ∑ i, ((∑ a, x.1 i a * y.1 i a) + (∑ a, x.2.1 i a * y.2.1 i a)
    + (∑ a, x.2.2 i a * y.2.2 i a))

def sizeSq (x : Weights ι G) := networkSqNorm x.1 x.2.1 x.2.2

omit [Group G] in
theorem parameterPair_self (x : Weights ι G) : parameterPair x x = sizeSq x := by
  simp only [parameterPair, sizeSq, networkSqNorm, parameterSqNorm, sqNorm, pow_two]

/-- Complete integral solution: the three blocks are locally absolutely
continuous with the displayed velocity; a.e. its negative is the counting-ℓ²
Riesz representative of an element of the actual Clarke hull. -/
structure IsClarkeFlow (rate : ℝ) (x v : ℝ → Weights ι G) : Prop where
  u : ∀ i a, IntegralCurve (fun t => (x t).1 i a) (fun t => (v t).1 i a)
  w : ∀ i a, IntegralCurve (fun t => (x t).2.1 i a) (fun t => (v t).2.1 i a)
  z : ∀ i a, IntegralCurve (fun t => (x t).2.2 i a) (fun t => (v t).2.2 i a)
  inclusion : ∀ᵐ t ∂volume.restrict (Ici 0), ∃ p ∈ clarkeHull (energy rate) (x t),
    ∀ y, p y = -parameterPair (v t) y

variable {rate : ℝ} {x v : ℝ → Weights ι G}

theorem IsClarkeFlow.cont (h : IsClarkeFlow rate x v) : ContinuousOn x (Ici 0) :=
  (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun a => (h.u i a).cont).prodMk
    ((continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun a => (h.w i a).cont).prodMk
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun a => (h.z i a).cont))

theorem IsClarkeFlow.integral (h : IsClarkeFlow rate x v) {b : ℝ} (hb : 0 ≤ b) :
    sizeSq (x b) - sizeSq (x 0) = -2 * ∫ t in (0:ℝ)..b, radialPair rate (x t) := by
  have H : Balance b (fun t => sizeSq (x t)) (fun t => parameterPair (v t) (x t)) :=
    Balance.sum (fun i => ((Balance.sum fun a => (h.u i a).balance hb).add
      (Balance.sum fun a => (h.w i a).balance hb)).add
      (Balance.sum fun a => (h.z i a).balance hb))
  have hae : (fun t => parameterPair (v t) (x t)) =ᵐ[volume.restrict (Ioc 0 b)]
      (fun t => -radialPair rate (x t)) := by
    have hall := ae_mono (Measure.restrict_mono_set (μ := volume)
      (show Ioc 0 b ⊆ Ici 0 from fun _ ht => ht.1.le)) h.inclusion
    filter_upwards [hall] with t ht
    obtain ⟨p, hp, hr⟩ := ht
    rw [← clarke_radial_identity rate (x t) hp, hr, neg_neg]
  rw [H.change, integral_congr_ae hae, integral_neg, intervalIntegral.integral_of_le hb]
  ring


/-- Although x need not be differentiable at each time, its squared
Euclidean norm is: the radial integrand is continuous across gate changes. -/
theorem IsClarkeFlow.squared_deriv (h : IsClarkeFlow rate x v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => sizeSq (x s)) (-2 * radialPair rate (x t)) t := by
  have hc : ContinuousOn (fun s => radialPair rate (x s)) (Ici 0) :=
    (radialPair_continuous rate).comp_continuousOn h.cont
  have hi : IntervalIntegrable (fun s => radialPair rate (x s)) volume 0 t :=
    ContinuousOn.intervalIntegrable (hc.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self))
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ici_mem_nhds ht))
  apply (((hd.const_mul (-2)).add_const (sizeSq (x 0))).congr_of_eventuallyEq)
  filter_upwards [Ici_mem_nhds ht] with s hs
  exact sub_eq_iff_eq_add.mp (h.integral hs)

#print axioms parameterPair_self
#print axioms IntegralCurve.square
#print axioms IsClarkeFlow.integral
#print axioms IsClarkeFlow.squared_deriv
end
end MAIS.Decay
