module

public import LogRank.JadeCompact

/-! Isolate two interchangeable slots in a product and in the length objective. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Compression Square
open Fold (size size_nn size_sq ray ray_le ray_unit)
variable {I : Type} [Fintype I] {x y z v : I → ℝ} {M c : ℝ} {q : (I → ℝ) → ℝ}


variable {s : ℕ} {i j : Fin s} {T : Type} [CommRing T]

def others (i j : Fin s) := (univ.erase i).erase j

def replace (x : Fin s → I → ℝ) (i j : Fin s) (v : I → ℝ) : Fin s → I → ℝ :=
  fun a => if a = i ∨ a = j then v else x a

omit [Fintype I] in
theorem outside (x : Fin s → I → ℝ) (v : I → ℝ) {a : Fin s} (ha : a ∈ others i j) :
    replace x i j v a = x a := by
  simp only [others,mem_erase,mem_univ] at ha
  exact ite_eq_right (not_or.mpr ⟨ha.2.1,ha.1⟩)

omit [Fintype I] in
theorem sum_pair (h : i ≠ j) (x : Fin s → I → ℝ) :
    (∑ a, x a) = (∑ a ∈ others i j, x a) + x i + x j := by
  have he : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ j⟩
  rw [others,add_right_comm,sum_erase_add _ _ he,sum_erase_add _ _ (mem_univ _)]

omit [Fintype I] in
theorem prod_pair (h : i ≠ j) (x : Fin s → I → ℝ) (A : (I → ℝ) → T) :
    (∏ a, A (x a)) = (∏ a ∈ others i j, A (x a)) * A (x i) * A (x j) := by
  have he : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ j⟩
  rw [others,mul_right_comm,prod_erase_mul _ _ he,prod_erase_mul _ _ (mem_univ _)]

theorem merit_replace (h : i ≠ j) (x : Fin s → I → ℝ) (v : I → ℝ) :
    merit (replace x i j v) = en ((∑ a ∈ others i j, x a) + v + v) := by
  rw [merit,sum_pair h]
  have ht := sum_congr (s₁ := others i j) rfl (fun a ha => outside x v ha)
  rw [ht]
  simp [replace]

omit [Fintype I] in
theorem prod_replace (h : i ≠ j) (x : Fin s → I → ℝ) (A : (I → ℝ) → T) (v : I → ℝ) :
    (∏ a, A (replace x i j v a)) = (∏ a ∈ others i j, A (x a)) * A v * A v := by
  rw [prod_pair h]
  have ht := prod_congr (s₁ := others i j) rfl (fun a ha => congrArg A (outside x v ha))
  rw [ht]
  simp [replace]

end LogRank.Jade
