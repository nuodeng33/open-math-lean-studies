module

public import LogRank.BandsSize

/-! Read the cubic Hankel matrix by concatenation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


def valAt (w : List V) (x y z : V) : ℝ :=
  if w = [x,y,z] then 1 else 0

def six (w : List V) (x y z : V) :=
  valAt w x y z + valAt w x z y + valAt w y x z +
    valAt w y z x + valAt w z x y + valAt w z y x

theorem cell_merge (u v : Key V 3) (x y z : V) :
    (merge V 3)ᵀ (u,v) ⬝ᵥ cell x y z = valAt (u.val ++ v.val) x y z := by
  simp only [cell,dotProduct,Pi.single_apply,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,ite_true,transpose_apply,merge,of_apply,three,valAt,eq_comm]

theorem read (i : ℕ) (l : A → ℕ) (u v : W A) (h : u ≠ empty _ _) :
    hankel (witness i l) u v =
      ∑ a, (scale i * six (u.val ++ v.val) (left a) (right a) (mark a) +
        scale (i+l a) * six (u.val ++ v.val) (small a) none (mark a)) := by
  rw [hankel,of_apply,ite_eq_right h]
  change (merge _ _)ᵀ (u,v) ⬝ᵥ witness i l = _
  simp only [witness,triple,dotProduct_sum,dotProduct_add,dotProduct_smul,
    smul_eq_mul,cell_merge,six]

theorem central_witness (i : ℕ) (l : A → ℕ) : central (witness i l) := by
  apply central_of_span
  have h := ((mem_positive _ _).1 (witness_mem i l)).1
  refine Submodule.span_mono ?_ h
  rintro _ ⟨s,rfl⟩
  exact ⟨_,rfl⟩

theorem reflect (i : ℕ) (l : A → ℕ) (u v : W A)
    (hu : u ≠ empty _ _) (hv : v ≠ empty _ _) :
    hankel (witness i l) u v = hankel (witness i l) v u := by
  rw [hankel,of_apply,of_apply,ite_eq_right hu,ite_eq_right hv]
  exact (central_witness i l).merge_pair _ _ _ _ List.perm_append_comm

end LogRank.Bands
