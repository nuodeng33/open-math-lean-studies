import RayBasis421
import RayInverse421
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Matrices in the original order of the variables. The inverse maps
the active coefficients to the actual physical chart. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

open Physical45
open scoped Matrix
def chartMatrix {n : ℕ} (F : Marks45.Chart →L[ℝ] (Fin n → ℝ)) :
    Matrix (Fin n) (Fin 39) ℝ :=
  LinearMap.toMatrix' (F.toLinearMap.comp Marks45.coordinates.toLinearMap)

theorem chartMatrix_entry {n : ℕ} (F : Marks45.Chart →L[ℝ] (Fin n → ℝ)) (i j) :
    chartMatrix F i j = F (basis j) i := rfl

theorem chartMatrix_eval {n : ℕ} (F : Marks45.Chart →L[ℝ] (Fin n → ℝ)) (v : Active) :
    chartMatrix F *ᵥ v = F (Marks45.unpack v) :=
  LinearMap.toMatrix'_mulVec (F.toLinearMap.comp Marks45.coordinates.toLinearMap) v

def chartInverse (V : Matrix (Fin 39) (Fin 39) ℝ) : Active →L[ℝ] Marks45.Chart :=
  (Marks45.coordinates.toLinearMap.comp V.mulVecLin).toContinuousLinearMap

theorem chartInverse_eval (V : Matrix (Fin 39) (Fin 39) ℝ) (v : Active) :
    chartInverse V v = Marks45.unpack (V *ᵥ v) := rfl

variable {F : Marks45.Chart →L[ℝ] Active} {V : Matrix (Fin 39) (Fin 39) ℝ} {B C : Matrix (Fin 39) (Fin 39) K}

theorem red_chart_inverse (inv : V * chartMatrix F = 1) :
    Function.LeftInverse (chartInverse V) F := by
  intro v
  have ev := chartMatrix_eval F (Marks45.pack v)
  rw [Marks45.unpack_pack] at ev
  rw [chartInverse_eval,←ev,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,Marks45.unpack_pack]

theorem red_inverse_column (h : ∀ i j, FRed (V i j) (C i j)) (j : Fin 39) :
    RInput (chartInverse V (Pi.single j 1)) (unflattenK (fun i => C i j)) := by
  rw [chartInverse_eval,Matrix.mulVec_single_one]
  exact red_unflatten (fun i => h i j)

theorem red_inverse_vector (h : ∀ i j, FRed (V i j) (C i j))
    {v : Active} {w : Fin 39 → K} (hv : ∀ i, FRed (v i) (w i)) :
    RInput (chartInverse V v) (unflattenK (C *ᵥ w)) :=
  red_unflatten (FRed.product h hv)

theorem observer_eval {n : ℕ} (D : Marks45.Chart →L[ℝ] (Fin n → ℝ))
    (i : Fin n) (v : Active) :
    D (Marks45.unpack v) i = dotProduct (fun j => D (basis j) i) v :=
  congrFun (chartMatrix_eval D v).symm i

theorem red_observer_column {n : ℕ} {D : Marks45.Chart →L[ℝ] (Fin n → ℝ)} {i : Fin n}
    {d : Fin 39 → K} (h : ∀ i j, FRed (V i j) (C i j))
    (hd : ∀ j, FRed (D (basis j) i) (d j)) (j : Fin 39) :
    FRed (D (chartInverse V (Pi.single j 1)) i) (dotProduct d (fun r => C r j)) := by
  rw [chartInverse_eval,Matrix.mulVec_single_one,observer_eval]
  exact FRed.dot hd (fun r => h r j)

theorem red_observer_vector {n : ℕ} {D : Marks45.Chart →L[ℝ] (Fin n → ℝ)} {i : Fin n}
    {d : Fin 39 → K} (h : ∀ i j, FRed (V i j) (C i j))
    (hd : ∀ j, FRed (D (basis j) i) (d j))
    {v : Active} {w : Fin 39 → K} (hv : ∀ k, FRed (v k) (w k)) :
    FRed (D (chartInverse V v) i) (dotProduct d (C *ᵥ w)) := by
  rw [chartInverse_eval,observer_eval]
  exact FRed.dot hd (FRed.product h hv)

#print axioms red_chart_inverse
#print axioms red_inverse_column
#print axioms red_inverse_vector
#print axioms red_observer_column
#print axioms red_observer_vector
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
