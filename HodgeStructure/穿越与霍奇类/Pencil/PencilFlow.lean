import PencilBase
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Module Matrix PowerSeries
noncomputable section
namespace PencilRows

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  (d : Derivation ℤ K K) (A : Matrix ι ι K)

def connection : Rule K (ι → K) Unit where
  act := fun _ => {
    toFun := fun v j => d (v j) + (v ᵥ* A) j
    map_zero' := by ext; simp
    map_add' := by
      intro x y
      ext i
      simp only [Pi.add_apply, map_add, add_vecMul]
      ring }
  d := fun _ => d
  Leibniz := by
    intro i c v
    ext j
    change d ((c • v) j) + ((c • v) ᵥ* A) j = _
    simp only [Pi.smul_apply,smul_eq_mul,d.leibniz,smul_vecMul,Pi.add_apply]
    change _ = d c * v j + c * (d (v j) + (v ᵥ* A) j)
    ring

def evalRow (v : ι → K) : Dual K (ι → K) where
  toFun := fun r => r ⬝ᵥ v
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' c r := smul_dotProduct c r v

variable [CharZero K]

def evolution (v : ι → K) : (ι → K) →+ PowerSeries K :=
  expAdd (connection d A) (evalRow v)

variable [DecidableEq ι]

def solution (v : ι → K) (i : ι) := evolution d A v (Pi.single i 1)

theorem combine (v r : ι → K) :
    evolution d A v r = ∑ i, taylorMap d (r i) * solution d A v i := by
  have hb : ∑ i, r i • (Pi.single i 1 : ι → K) = r := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = evolution d A v (∑ i, r i • (Pi.single i 1 : ι → K)) :=
      congrArg (evolution d A v) hb.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        semilinear (connection d A) (evalRow v) d (fun _ => rfl) (r i) (Pi.single i 1)

theorem initial (v : ι → K) (i : ι) : constantCoeff (solution d A v i) = v i := by
  change constantCoeff (expAdd _ _ _) = _
  rw [(expAdd_flow (connection d A) (evalRow v)).1]
  exact single_one_dotProduct i v

omit [CharZero K] in
theorem basis (i : ι) : (connection d A).act () (Pi.single i 1) = A i := by
  ext j
  change d ((Pi.single i 1 : ι → K) j) + ((Pi.single i (1 : K)) ᵥ* A) j = A i j
  rw [single_one_vecMul]
  by_cases hi : j = i
  · subst j
    simp [d.map_one_eq_zero]
  · simp [Pi.single_eq_of_ne hi]

theorem equation (v : ι → K) (i : ι) :
    derivative (solution d A v i) = ∑ j, taylorMap d (A i j) * solution d A v j := by
  change derivative (expAdd (connection d A) (evalRow v) (Pi.single i 1)) = _
  rw [(expAdd_flow (connection d A) (evalRow v)).2, basis]
  exact combine d A v (A i)

end PencilRows
end