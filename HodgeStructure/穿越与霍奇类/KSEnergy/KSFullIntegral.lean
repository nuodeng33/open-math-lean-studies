import KSFullMetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

namespace KSEnergy
open KSClifford MeasureTheory Finset
noncomputable section

variable {X N : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Fintype N]

/-- The integrated scalar and its pointwise continuity. -/
structure HasValue (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  cont : Continuous f
  int : Integrable f μ
  value : ∫ x, f x ∂μ = a

namespace HasValue
variable {f g : X → ℝ} {a b : ℝ}

theorem left (h : HasValue μ f a) (r : ℝ) : HasValue μ (fun x => r * f x) (r*a) :=
  ⟨continuous_const.mul h.cont, h.int.const_mul r,
    by rw [integral_const_mul,h.value]⟩

theorem right (h : HasValue μ f a) (r : ℝ) : HasValue μ (fun x => f x * r) (a*r) :=
  ⟨h.cont.mul continuous_const,h.int.mul_const r,
    by rw [integral_mul_const,h.value]⟩

theorem minus (h : HasValue μ f a) : HasValue μ (fun x => -f x) (-a) :=
  ⟨h.cont.neg,h.int.neg,by rw [integral_neg,h.value]⟩

theorem sub (h : HasValue μ f a) (k : HasValue μ g b) :
    HasValue μ (fun x => f x-g x) (a-b) :=
  ⟨h.cont.sub k.cont,h.int.sub k.int,by rw [integral_sub h.int k.int,h.value,k.value]⟩

theorem total {f : N → X → ℝ} {a : N → ℝ} (h : ∀ i, HasValue μ (f i) (a i)) :
    HasValue μ (fun x => ∑ i, f i x) (∑ i, a i) := by
  have hi : ∀ i ∈ univ, Integrable (f i) μ := fun i _ => (h i).int
  refine ⟨continuous_finsetSum univ (fun i _ => (h i).cont),integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => (h i).value

theorem zero [μ.IsOpenPosMeasure] (h : HasValue μ f 0) (hf : ∀ x, 0 ≤ f x) : ∀ x, f x = 0 := by
  have e := (integral_eq_zero_iff_of_nonneg hf h.int).mp h.value
  exact congrFun (Measure.eq_of_ae_eq e h.cont continuous_const)

end HasValue

/-- This hypothesis only concerns the four-form and its coordinate
integrals. No globally continuous choice of colour frame is required. -/
def recorded (μ : Measure X) (Q : X → Tensor ℝ N) (T : Tensor ℝ N) :=
   ∀ i j k l, HasValue μ (fun x => Q x i j k l) (T i j k l)

theorem readCon {Q : X → Tensor ℝ N} {T : Tensor ℝ N} (h : recorded μ Q T)
    (B : Mat ℝ N) (a b : N) :
    HasValue μ (fun x => con (Q x) B a b) (con T B a b) := by
  simp only [con,Matrix.of_apply]
  apply HasValue.total
  intro i
  apply HasValue.total
  intro j
  exact (h a b i j).right _

theorem readCharge {Q : X → Tensor ℝ N} {T : Tensor ℝ N} (h : recorded μ Q T) (B : Mat ℝ N) :
    HasValue μ (fun x => charge (Q x) B) (charge T B) := by
  simp only [charge,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply HasValue.minus
  apply HasValue.total
  intro i
  apply HasValue.total
  intro j
  exact (readCon h B j i).left _

end
end KSEnergy
