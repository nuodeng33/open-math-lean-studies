module

public import StructureCompetition.BinaryMode.Normalize
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! A local test for differentiable feasible curves with a positive term of order at most three. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n}

def ThirdOrder (T : Tensor m n) : Prop :=
  ∀ A : ℝ → Tensor m n, A 0 = T → DifferentiableAt ℝ A 0 →
    (∀ᶠ t in 𝓝[>] (0:ℝ), Feasible (A t)) →
      ∀ p : ℕ, p ≤ 3 → ∀ f : ℝ → ℝ, ContinuousAt f 0 →
        (∀ᶠ t in 𝓝[>] (0:ℝ), t^p * f t ≤ energy (A t) - energy T) → f 0 ≤ 0

theorem maximum_third (h : EnergyMaximum T) : ThirdOrder T := by
  intro A h0 hd hf p _ f hc hg
  by_contra! hp
  have ha : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 T) := by
    simpa only [ContinuousWithinAt,h0] using hd.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<f t :=
    (hc.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hpos,hb,hs,hh⟩ := (ht.and (he.and (hf.and (hg.and (ha.eventually h))))).exists
  exact ((mul_pos (pow_pos ht p) hpos).trans_le hs).not_ge (sub_nonpos.mpr (hh hb))

theorem third_lower (h : ThirdOrder T) {A : ℝ → Tensor m n} (h0 : A 0=T)
    (hd : DifferentiableAt ℝ A 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Feasible (A t)) {p : ℕ} (hp : p ≤ 3)
    {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), t^p * f t = energy (A t) - energy T) :
    f 0 ≤ 0 :=
  h A h0 hd (hf.filter_mono nhdsWithin_le_nhds) p hp f hc
    ((he.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le)

theorem third_odd (h : ThirdOrder T) {A : ℝ → Tensor m n} (h0 : A 0=T)
    (hd : DifferentiableAt ℝ A 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Feasible (A t)) {p : ℕ} (hp : p ≤ 3) (ho : Odd p)
    {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), t^p * f t = energy (A t) - energy T) :
    f 0 = 0 := by
  refine le_antisymm (third_lower h h0 hd hf hp hc he) (neg_nonpos.mp ?_)
  let B := fun t : ℝ => A (-t)
  let g := fun t : ℝ => -f (-t)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ)
  have hB : DifferentiableAt ℝ B 0 :=
    (show DifferentiableAt ℝ A (-(0:ℝ)) by rwa [neg_zero]).comp 0 (differentiableAt_id.neg)
  have hC : ContinuousAt g 0 := by
    have hl := hc.tendsto.comp hneg
    simpa [g,ContinuousAt,Function.comp_def] using hl.neg
  have hE : ∀ᶠ t in 𝓝 (0:ℝ), t^p * g t = energy (B t)-energy T := by
    filter_upwards [hneg.eventually he] with t ht
    change (-t)^p * f (-t) = _ at ht
    rw [ho.neg_pow,neg_mul] at ht
    unfold g B
    rw [mul_neg,ht]
  simpa only [g,neg_zero] using third_lower h (by simpa [B] using h0 : B 0=T) hB
    (hneg.eventually hf) hp hC hE

end
end StructureCompetition.BinaryMode
