import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace NoLoss

variable {A R : Type*} [CommRing A] [CommRing R]

/-- Coefficients of c(T ⊗ L^a) with u the first class of L and c = c(T). -/
def twist (D a : ℕ) (u : A) (c : ℕ → A) (j : ℕ) : A :=
  ∑ i ∈ Finset.range (j+1), (Nat.choose (D-j+i) i : A) * (a*u)^i * c (j-i)

/-- Truncated coefficients of c(T) / c(T ⊗ L^a). -/
structure Chern (D a : ℕ) (u : A) where
  c : ℕ → A
  v : ℕ → A
  c0 : c 0 = 1
  v0 : v 0 = 1
  prod : ∀ j : ℕ, 0 < j → j ≤ D →
    c j = v j + ∑ i ∈ Finset.range j, v i * twist D a u c (j-i)

namespace Chern
variable {D a : ℕ} {u : A} (w : Chern D a u)
include w

theorem first (hD : 0 < D) : w.v 1 = -(((D*a : ℕ) : A) * u) := by
  have e := w.prod 1 (by decide) hD
  have sr : D - 1 + 1 = D := Nat.sub_add_cancel hD
  simp [Finset.sum_range_succ, twist, w.v0, w.c0, sr] at e
  rw [eq_sub_of_add_eq e.symm, Nat.cast_mul]
  ring

theorem adjacent {B : Type*} [CommRing B] (q : A →+* B)
    (hD : 0 < D) (hv : q (w.v 1) = 0)
    (ht : q (((D*a+1 : ℕ) : A) * u) = 0) : q u = 0 := by
  have e : w.v 1 + ((D*a+1 : ℕ) : A) * u = u := by
    rw [w.first hD, Nat.cast_succ]
    ring
  have e := congrArg q e
  rwa [map_add, hv, ht, zero_add, eq_comm] at e

omit w in
theorem twistImage (φ : A →+* R) (h : φ u = 0) (j : ℕ) (c : ℕ → A) :
    φ (twist D a u c j) = φ (c j) := by
  rw [twist, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp
  · intro i _ hi
    simp [h, zero_pow hi]

theorem positive (φ : A →+* R) (h : φ u = 0) :
    ∀ j : ℕ, 0 < j → j ≤ D → φ (w.v j) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hD
    have e := congrArg φ (w.prod j hj hD)
    rw [map_add, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hj)] at e
    · rw [w.v0, one_mul, Nat.sub_zero, twistImage φ h] at e
      exact add_right_cancel ((zero_add _).trans e).symm
    · intro i hi hi0
      have hij := Finset.mem_range.mp hi
      rw [map_mul, ih i hij (Nat.pos_of_ne_zero hi0) (Nat.le_trans hij.le hD), zero_mul]

end Chern
end NoLoss
