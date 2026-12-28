module

public import LogRank.SampleRegular

/-! A two-input contraction gives a one-input contraction in each section. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

def simple (a b : I → ℝ) : I × I → ℝ := fun p => a p.1 * b p.2

theorem simple_sq (a b : I → ℝ) :
    simple a b ⬝ᵥ simple a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  rw [dotProduct,dotProduct,dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold simple
  ring

def fixLeft (Q : Matrix J (I × I) ℝ) (a : I → ℝ) : Matrix J I ℝ :=
  Matrix.of fun j i => ∑ k, Q j (k,i) * a k

def fixRight (Q : Matrix J (I × I) ℝ) (b : I → ℝ) : Matrix J I ℝ :=
  Matrix.of fun j i => ∑ k, Q j (i,k) * b k

variable {Q : Matrix J (I × I) ℝ}

theorem test_left (Q : Matrix J (I × I) ℝ) (a b : I → ℝ) :
    test (fixLeft Q a) b = test Q (simple a b) := by
  have he : fixLeft Q a *ᵥ b = Q *ᵥ simple a b := by
    ext j
    simp only [mulVec,dotProduct,fixLeft,of_apply,simple,Finset.sum_mul,Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [mul_assoc]
  rw [test,test,he]

theorem test_right (Q : Matrix J (I × I) ℝ) (a b : I → ℝ) :
    test (fixRight Q b) a = test Q (simple a b) := by
  have he : fixRight Q b *ᵥ a = Q *ᵥ simple a b := by
    ext j
    simp only [mulVec,dotProduct,fixRight,of_apply,simple,Finset.sum_mul,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_assoc,mul_comm (b _)]
  rw [test,test,he]

theorem Contractive.left (h : Contractive Q) {a : I → ℝ} (ha : a ⬝ᵥ a ≤ 1) :
    Contractive (fixLeft Q a) := by
  intro b
  rw [test_left]
  apply (h _).trans
  rw [simple_sq]
  exact mul_le_of_le_one_left (Angle.nn _) ha

theorem Contractive.right (h : Contractive Q) {b : I → ℝ} (hb : b ⬝ᵥ b ≤ 1) :
    Contractive (fixRight Q b) := by
  intro a
  rw [test_right]
  apply (h _).trans
  rw [simple_sq]
  exact mul_le_of_le_one_right (Angle.nn _) hb

theorem paired_left (Q : Matrix J (I × I) ℝ) (w : Y → I → ℝ) (i j : Y) :
    paired Q w i j = test (fixLeft Q (w i)) (w j) := (test_left _ _ _).symm

theorem paired_right (Q : Matrix J (I × I) ℝ) (w : Y → I → ℝ) (i j : Y) :
    paired Q w i j = test (fixRight Q (w j)) (w i) := (test_right _ _ _).symm

theorem paired_le (hQ : Contractive Q) (hw : ∀ i, w i ⬝ᵥ w i ≤ 1) (i j : Y) :
    paired Q w i j ≤ 1 := by
  rw [paired_left]
  exact ((hQ.left (hw i)) _).trans (hw j)

end LogRank.Moment
