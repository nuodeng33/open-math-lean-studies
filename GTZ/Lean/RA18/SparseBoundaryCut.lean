module

public import RA18.SparseBoundary
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A nonzero row of zero limiting weight imposes one homogeneous
equation. Restriction to its kernel reduces the rank without changing
the remaining coordinates or the total weight. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} {r : ℕ} {A : Matrix ι (Fin (r+1)) ℝ}
  {w : ι → ℝ} {i : ι} {j : Fin (r+1)}

private def eliminate (A : Matrix ι (Fin (r+1)) ℝ) (i : ι) (j : Fin (r+1)) :
    Matrix ι (Fin r) ℝ :=
  Matrix.of fun k l => A k (j.succAbove l) - A k j / A i j * A i (j.succAbove l)

private theorem eliminated (hj : A i j ≠ 0) {x : Fin (r+1) → ℝ} (hx : (A *ᵥ x) i = 0) :
    eliminate A i j *ᵥ (fun l => x (j.succAbove l)) = A *ᵥ x := by
  have he : (∑ l, A i (j.succAbove l) * x (j.succAbove l)) = -(A i j * x j) := by
    rw [mulVec,dotProduct,Fin.sum_univ_succAbove _ j] at hx
    exact eq_neg_of_add_eq_zero_right hx
  funext k
  simp only [mulVec,dotProduct,eliminate,of_apply,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [Fin.sum_univ_succAbove (fun l => A k l * x l) j,he,mul_neg,
    ← mul_assoc,div_mul_cancel₀ _ hj]
  ring

private theorem elim_full (ha : Function.Injective A.mulVec) (hj : A i j ≠ 0) :
    Function.Injective (eliminate A i j).mulVec := by
  let lift := fun u : Fin r → ℝ =>
    Fin.insertNth (α := fun _ => ℝ) j
      (-(∑ l, A i (j.succAbove l) * u l)/A i j) u
  have hz (u : Fin r → ℝ) : (A *ᵥ lift u) i = 0 := by
    rw [mulVec,dotProduct,Fin.sum_univ_succAbove _ j]
    simp only [lift,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    rw [mul_div_cancel₀ _ hj,neg_add_cancel]
  have he (u : Fin r → ℝ) : eliminate A i j *ᵥ u = A *ᵥ lift u := by
    have ht := eliminated hj (hz u)
    simpa only [lift,Fin.insertNth_apply_succAbove] using ht
  intro u v huv
  rw [he,he] at huv
  funext l
  simpa only [lift,Fin.insertNth_apply_succAbove] using congrFun (ha huv) (j.succAbove l)

theorem drop_zero [Fintype ι] (ha : Function.Injective A.mulVec) (hb : Boundary A w)
    (hi : w i = 0) (hj : A i j ≠ 0) :
    ∃ B : Matrix ι (Fin r) ℝ, Function.Injective B.mulVec ∧ Boundary B w := by
  classical
  refine ⟨eliminate A i j,elim_full ha hj,fun S hs => ?_⟩
  obtain ⟨x,y,hx,hy,he⟩ := hb (insert i S) ((card_insert_le _ _).trans (Nat.succ_le_succ hs))
  have hz := he i (mem_insert_self _ _)
  rw [hi,Real.sqrt_zero,zero_mul] at hz
  refine ⟨fun l => x (j.succAbove l),y,?_,hy,?_⟩
  · rwa [eliminated hj hz]
  rw [eliminated hj hz]
  exact fun u hu => he u (mem_insert_of_mem hu)

end RA18.Weight
