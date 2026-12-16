import O50Weights
import O50Gamma

/-! # O50: normalize independent Gamma coordinates, then take the specified
order statistic. Dirichlet is defined independently of encoder weights. -/

open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace O50
noncomputable section

variable {m k : ℕ} {σ : ℝ}

def normalize (x : Row m) : Row m := fun i => x i / ∑ j, x j

@[fun_prop] theorem mnormalize : Measurable (normalize (m:=m)) := by
  unfold normalize
  fun_prop

/-- Symmetric Dirichlet(1/2,...,1/2) via normalized iid Gamma variables
with shape 1/2 and a common rate 1/2. -/
def dirichletHalf (m : ℕ) : Measure (Row m) :=
  (Measure.pi fun _ : Fin m => halfGamma).map normalize

instance : IsProbabilityMeasure (dirichletHalf m) :=
  Measure.isProbabilityMeasure_map mnormalize.aemeasurable

def rowDist (x : Row m) := normalize (sqRow x)

@[fun_prop] theorem mrowDist : Measurable (rowDist (m:=m)) :=
  mnormalize.comp msqRow

private theorem scale (σ : ℝ) : (gauss 1).map (σ * ·) = gauss σ := by
  have he : gauss 1 = gaussianReal 0 1 := by unfold gauss; congr 1; ext; norm_num
  rw [he, gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

theorem dirichlet_row (m : ℕ) (hσ : 0 < σ) :
    (rowLaw m σ).map rowDist = dirichletHalf m := by
  let T : Row m → Row m := fun x i => σ*x i
  have hT : Measurable T := by unfold T; fun_prop
  have he : (rowLaw m 1).map T = rowLaw m σ := by
    rw [rowLaw, Measure.pi_map_pi (f:=fun _ : Fin m => (σ * ·))
      (fun _ => by fun_prop)]
    simp only [scale, rowLaw]
  have hs : rowDist ∘ T = rowDist := by
    funext x i
    simp only [Function.comp_apply, T, rowDist, normalize, sqRow, mul_pow, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hσ.ne')
  rw [← he, Measure.map_map mrowDist hT, hs]
  have hsq : (rowLaw m 1).map sqRow = Measure.pi fun _ : Fin m => halfGamma := by
    rw [rowLaw, show sqRow (m:=m) = (fun x i => x i ^ 2) from rfl,
      Measure.pi_map_pi (f:=fun _ : Fin m => (fun x : ℝ => x^2))
      (fun _ => by fun_prop)]
    simp only [normal_square]
  rw [dirichletHalf, ← hsq, Measure.map_map mnormalize msqRow]
  rfl

def normalizeRows (w : Enc m k) : Enc m k := fun j => normalize (w j)
def statistic (w : Enc m k) : ℝ := ⨅ j, ⨆ i, w j i
def Z (m k : ℕ) : Measure ℝ := (Measure.pi fun _ : Fin k => dirichletHalf m).map statistic

@[fun_prop] theorem mnormalizeRows : Measurable (normalizeRows (m:=m) (k:=k)) := by
  unfold normalizeRows
  fun_prop

@[fun_prop] theorem mstatistic : Measurable (statistic (m:=m) (k:=k)) := by
  unfold statistic
  exact Measurable.iInf fun j => Measurable.iSup fun i =>
    (measurable_pi_apply i).comp (measurable_pi_apply j)

instance : IsProbabilityMeasure (Z m k) :=
  Measure.isProbabilityMeasure_map mstatistic.aemeasurable

theorem dirichlet_rows (m k : ℕ) (hσ : 0 < σ) :
    (encLaw m k σ).map (normalizeRows ∘ squares) = Measure.pi fun _ : Fin k => dirichletHalf m := by
  change (Measure.pi fun _ : Fin k => rowLaw m σ).map (fun w j => rowDist (w j)) = _
  rw [Measure.pi_map_pi (f:=fun _ : Fin k => rowDist) (fun _ => mrowDist.aemeasurable)]
  simp only [dirichlet_row m hσ]

def obs (w : Enc m k) := statistic (normalizeRows (squares w))

@[fun_prop] theorem mobs : Measurable (obs (m:=m) (k:=k)) :=
  mstatistic.comp (mnormalizeRows.comp msquares)

theorem event_obs (hσ : 0 < σ) {B : Set ℝ} (hB : MeasurableSet B) :
    sampleLaw m k σ {u | u ∈ event m k ∧ obs u.1 ∈ B} = mass m k * Z m k B := by
  rw [Z, ← dirichlet_rows m k hσ, Measure.map_apply mstatistic hB,
    Measure.map_apply (mnormalizeRows.comp msquares) (mstatistic hB)]
  exact joint hσ (mnormalizeRows (mstatistic hB))

end
end O50

#print axioms O50.dirichlet_row
#print axioms O50.event_obs
