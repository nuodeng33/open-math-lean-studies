import WindowTraceTable
import WindowStability

open Module
open scoped Classical
noncomputable section
namespace OrderWindow

variable {K : Type*} [NormedField K] [IsAlgClosed K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_stability (A : Matrix ι ι K) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j < modes A, ‖(A^(n+1+j)).trace‖ ≤ B) :
    ‖(A^n).trace‖ ≤ (price (active (Matrix.toLinAlgEquiv' A)) - 1)*B := by
  let f := Matrix.toLinAlgEquiv' A
  let w := fun μ => (multiplicity f μ : K)
  have hs (i : ℕ) (hi : 0 < i) : (A^i).trace = mass (active f) w i := by
    have e := positive_power f hi
    unfold f at e
    rw [← map_pow] at e
    rw [← Matrix.trace_mulVecLin_eq]
    exact e
  rw [hs _ hn]
  apply quantitative (active f) (Finset.notMem_erase _ _) w _ hB
  intro j hj
  rw [← hs _ (by omega)]
  exact h j hj

end OrderWindow
end
