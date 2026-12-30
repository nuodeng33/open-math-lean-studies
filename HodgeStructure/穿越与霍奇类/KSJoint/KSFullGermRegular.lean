import KSFullLegs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Order.Filter.Germ.Basic

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

abbrev I := Fin 8
abbrev V := I → ℂ

def goodAt (f : V → ℂ) (x : V) :=
  ContDiffAt ℝ ∞ f x ∧ DifferentiableAt ℂ f x

def good (f : V → ℂ) := ∀ᶠ x in 𝓝 0, goodAt f x

theorem chart {f : V → ℂ} (h : ContDiffAt ℂ ω f 0) : good f := by
  filter_upwards [h.eventually (by simp)] with x u
  exact ⟨(u.of_le (by simp)).restrict_scalars ℝ,u.differentiableAt (by simp)⟩

theorem global {f : V → ℂ} (h : ContDiff ℂ ω f) : good f := chart h.contDiffAt

theorem component (i : I) : good (fun x => x i) := global (by fun_prop)

theorem const (z : ℂ) : good (fun _ => z) := global contDiff_const

theorem add {f g : V → ℂ} (a : good f) (b : good g) : good (f+g) := by
  filter_upwards [a,b] with x h k
  exact ⟨h.1.add k.1,h.2.add k.2⟩

theorem sub {f g : V → ℂ} (a : good f) (b : good g) : good (f-g) := by
  filter_upwards [a,b] with x h k
  exact ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem mul {f g : V → ℂ} (a : good f) (b : good g) : good (f*g) := by
  filter_upwards [a,b] with x h k
  exact ⟨h.1.mul k.1,h.2.mul k.2⟩

theorem neg {f : V → ℂ} (a : good f) : good (-f) := by
  filter_upwards [a] with x h
  exact ⟨h.1.neg,h.2.neg⟩

theorem comp {f : V → ℂ} (p : good f) (A : V →L[ℂ] V) :
    good (f ∘ A) := by
  have e : Tendsto A (𝓝 (0:V)) (𝓝 0) := by simpa using (A.continuous.continuousAt (x:=0)).tendsto
  filter_upwards [e.eventually p] with x h
  exact ⟨h.1.comp x (A.restrictScalars ℝ).contDiff.contDiffAt,
     h.2.comp x A.differentiable.differentiableAt⟩

def unitVector (i : I) : V := Pi.single i 1

def axis (i : I) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i

def clip (i : I) : V →L[ℂ] V := ContinuousLinearMap.id ℂ V - (axis i).smulRight (unitVector i)

theorem clipEq (i : I) (x : V) : clip i x = x - x i • unitVector i := rfl

theorem clipAt (i : I) (x : V) : clip i x i = 0 := by simp [clipEq,unitVector]

theorem off {i j : I} (h : j ≠ i) (x : V) : clip i x j = x j := by
  simp [clipEq,unitVector,h]

theorem clipFree {i : I} {x : V} (h : x i = 0) : clip i x = x := by
  rw [clipEq,h,zero_smul,sub_zero]

def vary (i : I) (x : V) (t : ℂ) := x+t • unitVector i

theorem varyLimit (i : I) (x : V) : Tendsto (vary i x) (𝓝[≠] 0) (𝓝 x) := by
  have k : Continuous (vary i x) := by unfold vary;fun_prop
  simpa [vary] using ((k.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))

theorem varyOften (i : I) (x : V) (z : x i = 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), vary i x t i ≠ 0 := by
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  simpa [vary,z,unitVector] using (show t ≠ 0 from ht)

end
end KSGerm