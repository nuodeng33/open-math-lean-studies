import TiltLine
import Mathlib.Algebra.Algebra.Rat

namespace TiltChoice
open Matrix Finset
noncomputable section

variable {I : Type*} [Fintype I] {Q : Matrix I I ℝ} {x y : I → ℝ}

theorem full_nonneg (ha : Around Q x) (hx : cost Q x = 0) (y : I → ℝ) :
    0 ≤ cost Q y := (all_lines ha hx y).2

theorem radical (h : Q.IsSymm) (ha : Around Q x) (hx : cost Q x = 0) :
    Q *ᵥ x = 0 := by
  classical
  funext i
  have he := (all_lines ha hx (Pi.single i 1)).1
  rw [dotProduct_mulVec,dotProduct_single, single_dotProduct, one_mul,mul_one,
    ← Matrix.mulVec_transpose,h.eq] at he
  change (Q *ᵥ x) i = 0
  linarith

theorem worldwide (hq : ∀ z, 0 ≤ cost Q z) (x : I → ℝ) : Around Q x :=
  fun _ => ⟨1,one_pos, fun _ _ => hq _⟩

theorem single_value [DecidableEq I] (Q : Matrix I I ℝ) (i : I) :
    cost Q (Pi.single i 1) = Q i i := by
  unfold cost
  rw [single_dotProduct,Matrix.mulVec_single_one,one_mul]
  rfl

theorem cross_zero (hs : Q.IsSymm) (hq : ∀ z, 0 ≤ cost Q z)
    {i : I} (hi : Q i i = 0) (j : I) : Q i j = 0 := by
  classical
  have h := radical hs (worldwide hq (Pi.single i 1)) ((single_value Q i).trans hi)
  rw [Matrix.mulVec_single_one] at h
  calc
    Q i j = Q j i := congrArg (fun A : Matrix I I ℝ => A j i) hs.eq
    _ = 0 := congrFun h j

theorem diagonal_nonneg (hq : ∀ z, 0 ≤ cost Q z) (i : I) : 0 ≤ Q i i := by
  classical
  rw [← single_value Q i]
  exact hq _

theorem by_trace (hs : Q.IsSymm) (ha : Around Q x) (hx : cost Q x = 0)
    (ht : Q.trace ≤ 0) : Q = 0 := by
  have hp := full_nonneg ha hx
  have hdiag := diagonal_nonneg hp
  ext i j
  have he : Q i i = 0 := by
    refine le_antisymm (?_ : Q i i ≤ 0) (hdiag i)
    apply le_trans _ ht
    exact Finset.single_le_sum (f := fun k => Q k k) (fun k _ => hdiag k) (mem_univ i)
  exact cross_zero hs hp he j

def lift (D : Matrix I I ℚ) := D.map (fun a => (a : ℝ))

theorem by_one {D : Matrix I I ℚ} (hs : (lift D).IsSymm)
    (ha : Around (lift D) x) (hx : cost (lift D) x = 0) (hi : LinearIndependent ℚ x) :
    D = 0 := by
  have h := radical hs ha hx
  ext i j
  apply Fintype.linearIndependent_iff.mp hi (D i) _ j
  simpa [Rat.smul_def,Matrix.mulVec,dotProduct,lift] using congrFun h i

end
end TiltChoice
