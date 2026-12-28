import WindowTrace
import WindowHankel

open Module
open scoped Classical
noncomputable section
namespace OrderWindow

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_table (A : Matrix ι ι K) {b : ℕ} (hb : 0 < b) :
    (table (fun t => (A^t).trace) b (modes A)).rank = modes A := by
  let f := Matrix.toLinAlgEquiv' A
  let w := fun μ => (multiplicity f μ : K)
  have hw : ∀ μ ∈ active f, w μ ≠ 0 :=
    fun μ hμ => Nat.cast_ne_zero.mpr (weight_ne (Finset.mem_of_mem_erase hμ))
  have he : table (fun t => (A^t).trace) b (modes A) =
      table (fun t => ∑ μ ∈ active f, w μ * μ^t) b (active f).card := by
    ext i j
    simp only [table,Matrix.of_apply]
    have e := positive_power f (show 0 < b+i.val+j.val by omega)
    unfold f at e
    rw [← map_pow] at e
    rw [← Matrix.trace_mulVecLin_eq]
    exact e
  rw [he]
  exact spectral_rank (active f) (Finset.notMem_erase _ _) w hw b

end OrderWindow
end
