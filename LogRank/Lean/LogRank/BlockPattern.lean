module

public import LogRank.BlockKernel
public import LogRank.BlockWalsh

/-! A nonzero entry of a selected Walsh kernel forces exactly one active block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


def pattern (x y : Square n) (i : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ a b, apart (x a b) (y a b) ↔ a = i ∧ b ∈ S

def slice (i : Fin n) (S : Finset (Fin n)) (z : Square n) : ℝ :=
  (∏ a, ∏ b, base (z a b)) * ∏ b ∈ S, tilt (z i b)

theorem slice_eq (i : Fin n) (S : Finset (Fin n)) (z : Square n) :
    slice i S z = ∏ a, ∏ b, multiplier (z a b) (a = i ∧ b ∈ S) := by
  simp only [slice,multiplier,prod_mul_distrib]
  congr 1
  symm
  rw [prod_eq_single i]
  · simp only [true_and]
    rw [← prod_filter]
    simp
  · intro a _ h
    simp [h]
  · simp

theorem slice_supported {x y : Square n} {i : Fin n} {S : Finset (Fin n)}
    (h : (∑ z, slice i S z * (phi z x * phi z y)) ≠ 0) :
    pattern x y i S := by
  let f (a b : Fin n) (s : Letter) :=
    multiplier s (a = i ∧ b ∈ S) * (atom s (x a b) * atom s (y a b))
  have he : ∏ a, ∏ b, ∑ s, f a b s ≠ 0 := by
    rw [← factor_square f]
    simpa only [f,slice_eq,phi,prod_mul_distrib] using h
  intro a b
  apply kernel_support
  intro hh
  exact he (prod_eq_zero (mem_univ a) (prod_eq_zero (mem_univ b) hh))

def Rich (f : Square n → Square n → Bool) : Prop :=
  ∀ i (S : Finset (Fin n)), n ≤ 64*S.card → ∀ x y, pattern x y i S → f x y = true

end LogRank.BlockLift
