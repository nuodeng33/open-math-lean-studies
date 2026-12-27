import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

open scoped BigOperators
open Matrix
namespace ChapterSixVolume
noncomputable section

/-- Anchor index zero; arbitrary maximizing index is obtained by permuting the
weights and coordinates. The input coordinate zero is the common radius. -/
def weightedChart {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ) :
    Fin (n+1)→ℝ := fun i => (if i=0 then σ else x i)*x 0 ^w i

def weightedDerivativeRow {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ)
    (i : Fin (n+1)) : (Fin (n+1)→ℝ) →L[ℝ] ℝ :=
  if i=0 then (σ*(w 0:ℝ)*x 0^(w 0-1)) • ContinuousLinearMap.proj 0
  else (x 0^w i) • ContinuousLinearMap.proj i +
       ((w i:ℝ)*x 0^(w i-1)*x i) • ContinuousLinearMap.proj 0

def weightedDerivative {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ) :
    (Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ) :=
  ContinuousLinearMap.pi (weightedDerivativeRow w σ x)

theorem weightedChart_hasFDerivAt {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ)
    (x : Fin (n+1)→ℝ) :
    HasFDerivAt (weightedChart w σ) (weightedDerivative w σ x) x := by
  unfold weightedChart weightedDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i=0
  · subst i
    simp only [ite_true,weightedDerivativeRow]
    have hp := (hasFDerivAt_apply (𝕜:=ℝ) (0:Fin (n+1)) x).pow (w 0)
    convert hp.const_mul σ using 1
    ext z
    simp
    ring
  · simp only [hi,ite_false,weightedDerivativeRow]
    have hp := (hasFDerivAt_apply (𝕜:=ℝ) (0:Fin (n+1)) x).pow (w i)
    have hq := hasFDerivAt_apply (𝕜:=ℝ) i x
    convert hq.mul hp using 1
    ext z
    simp
    ring

/-- Matrix of the actual derivative on the coordinate unit vectors. -/
def weightedJac {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => weightedDerivative w σ x (Pi.single j 1) i

theorem weightedJac_apply {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ)
    (x : Fin (n+1)→ℝ) (i j : Fin (n+1)) :
    weightedJac w σ x i j =
      (if j=0 then (if i=0 then σ else x i)*(w i:ℝ)*x 0^(w i-1) else 0) +
      (if i=j ∧ i≠0 then x 0^w i else 0) := by
  unfold weightedJac weightedDerivative weightedDerivativeRow
  simp only [ContinuousLinearMap.pi_apply]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j; simp
    · simp [hj]
  · by_cases hj : j=0
    · subst j; simp [hi]; ring
    · by_cases hij : i=j
      · subst j
        simp [hi]
      · simp [hi,hj,hij,Ne.symm hj]

theorem weightedJac_lower {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ) :
    (weightedJac w σ x).IsLowerTriangular := by
  intro i j hij
  change i<j at hij
  have hj : j≠0 := by intro hj; subst j; exact (Fin.not_lt_zero i) hij
  rw [weightedJac_apply]; simp [hj,hij.ne]

theorem weightedJac_diag0 {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ) :
    weightedJac w σ x 0 0=σ*(w 0:ℝ)*x 0^(w 0-1) := by
  rw [weightedJac_apply]
  simp

theorem weightedJac_diagSucc {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ)
    (i:Fin n) :
    weightedJac w σ x i.succ i.succ=x 0^w i.succ := by
  rw [weightedJac_apply]
  simp

/-- The actual radial derivative determinant has exponent total weight minus
one. At degree 44 the total weight is 812, hence the exponent is 811. -/
theorem weightedJac_det {n : ℕ} (w : Fin (n+1)→ℕ) (σ : ℝ) (x : Fin (n+1)→ℝ)
    (h0 : 0 < w 0) :
    (weightedJac w σ x).det=σ*(w 0:ℝ)*x 0^((∑ i,w i)-1) := by
  rw [Matrix.det_of_isLowerTriangular _ (weightedJac_lower w σ x),
    Fin.prod_univ_succ,weightedJac_diag0]
  simp_rw [weightedJac_diagSucc, Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc (σ*(w 0:ℝ)),←pow_add,Fin.sum_univ_succ]
  congr 2
  omega

def sevenSlots : List ℕ := [42,40,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]

def sevenWeights (i : Fin 37) : ℕ := 44-sevenSlots[i.val]!
theorem sevenWeightSum : ∑ i:Fin 37, sevenWeights i=812 := by decide +kernel
theorem sevenWeightPos (i : Fin 37) : 0<sevenWeights i := by fin_cases i <;> decide +kernel

def sevenTKChart (R c σ τ : ℝ) (x:Fin 2→ℝ) : Fin 2→ℝ :=
  ![σ*R^3*(x 0)^2, c*σ*R^3*(x 0)^2 + τ*R^5*x 0*x 1]

def sevenTKDerivative (R c σ τ : ℝ) (x:Fin 2→ℝ) : (Fin 2→ℝ) →L[ℝ] (Fin 2→ℝ) :=
  ContinuousLinearMap.pi ![
    (2*σ*R^3*x 0) • ContinuousLinearMap.proj 0,
    (2*c*σ*R^3*x 0+τ*R^5*x 1) • ContinuousLinearMap.proj 0 +
    (τ*R^5*x 0) • ContinuousLinearMap.proj 1]

theorem sevenTK_hasFDerivAt (R c σ τ : ℝ) (x:Fin 2→ℝ) :
    HasFDerivAt (sevenTKChart R c σ τ) (sevenTKDerivative R c σ τ x) x := by
  unfold sevenTKChart sevenTKDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  have h0 := hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) x
  have hsq := (h0.pow 2).const_mul (σ*R^3)
  have hmul := (h0.mul h1).const_mul (τ*R^5)
  fin_cases i
  · change HasFDerivAt (fun y : Fin 2→ℝ => σ*R^3*(y 0)^2)
      ((2*σ*R^3*x 0) • ContinuousLinearMap.proj 0) x
    convert hsq using 1
    ext z
    simp
    ring
  · change HasFDerivAt (fun y : Fin 2→ℝ => c*σ*R^3*(y 0)^2+τ*R^5*y 0*y 1)
      ((2*c*σ*R^3*x 0+τ*R^5*x 1) • ContinuousLinearMap.proj 0 +
        (τ*R^5*x 0) • ContinuousLinearMap.proj 1) x
    convert ((hsq.const_mul c).add hmul) using 1
    · funext z; simp; ring
    · ext z
      simp
      ring

def sevenTKJac (R c σ τ : ℝ) (x:Fin 2→ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => sevenTKDerivative R c σ τ x (Pi.single j 1) i

theorem sevenTKJac_det (R c σ τ : ℝ) (x:Fin 2→ℝ) :
    (sevenTKJac R c σ τ x).det=2*σ*τ*R^8*(x 0)^2 := by
  rw [Matrix.det_fin_two]
  simp [sevenTKJac,sevenTKDerivative,ContinuousLinearMap.pi_apply]
  ring

#print axioms weightedChart_hasFDerivAt
#print axioms weightedJac_det
#print axioms sevenTK_hasFDerivAt
#print axioms sevenTKJac_det
end
end ChapterSixVolume
