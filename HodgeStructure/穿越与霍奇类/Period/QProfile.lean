import QPositive
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace MixedPeriods
open Matrix MeasureTheory Complex
open scoped ComplexConjugate

variable {ι Ω : Type}

def phase (b : Bool) : ℝ := if b then 1 else -1

/-- Coefficients of a pair of one-forms in complex coordinates.
    Row two includes the normalizing sign of the reference volume. -/
def frame (s : Bool) (a b : ℂ) : Tile :=
  let r : ℂ := phase s
  !![a, r*conj b; -r*b, (-r)*(-r*conj a)]

theorem normalFrame (s : Bool) (a b : ℂ) :
    frame s a b = tile a ((phase s : ℂ)*conj b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> cases s <;> simp [frame,tile,phase]

structure Forms (ι : Type) where
  u : ι → ι → ℂ
  v : ι → ι → ℂ

def rotated (f : Forms ι) (s : ι → Bool) : Grid ι :=
  fun i j => frame (s i) (f.u i j) (f.v i j)

theorem rotated_ok (f : Forms ι) (s : ι → Bool) (i j : ι) : Shape (rotated f s i j) := by
  unfold rotated
  rw [normalFrame]
  apply tileShape

variable [Fintype ι] [DecidableEq ι]

def density (f : Forms ι) (s : ι → Bool) := (flatQ (rotated f s)).det

theorem density_ok (f : Forms ι) (s : ι → Bool) :
    0 ≤ (density f s).re ∧ (density f s).im = 0 := by
  obtain ⟨r,h,e⟩ := determinant _ (rotated_ok f s)
  unfold density
  rw [e]
  exact ⟨h,rfl⟩

variable [MeasurableSpace Ω]

def table (μ : Measure Ω) (f : Ω → Forms ι) (s : ι → Bool) : ℝ :=
  ∫ x, (density (f x) s).re ∂μ

theorem table_ok (μ : Measure Ω) (f : Ω → Forms ι) (s : ι → Bool) :
    0 ≤ table μ f s :=
  integral_nonneg fun x => (density_ok (f x) s).1

def charSign (A : Finset ι) (s : ι → Bool) : ℝ := ∏ i ∈ A, phase (s i)

def moment (μ : Measure Ω) (f : Ω → Forms ι) (A : Finset ι) :=
  ∑ s, table μ f s * charSign A s

theorem bound_moment (μ : Measure Ω) (f : Ω → Forms ι) (A : Finset ι) :
    |moment μ f A| ≤ moment μ f ∅ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro s _
  have h : ∀ i, |phase (s i)| = 1 := by intro i; cases s i <;> simp [phase]
  simp [charSign,abs_mul,abs_of_nonneg (table_ok μ f s),Finset.abs_prod,h]

theorem psd_table (μ : Measure Ω) (f : Ω → Forms ι) (w : Finset ι → ℝ) :
    0 ≤ ∑ s, table μ f s * (∑ A, w A * charSign A s)^2 :=
  Finset.sum_nonneg fun s _ => mul_nonneg (table_ok μ f s) (sq_nonneg _)

end MixedPeriods
