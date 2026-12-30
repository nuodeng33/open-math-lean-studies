module

public import LogRank.ForkCross

/-! Rank and image costs for character orbits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix
open scoped Classical
open LogRank.Spread

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

def orbit (W : Frame G) (p : Law G) : Matrix G G ℝ :=
  Matrix.of fun g x => Real.sqrt (p.val x) * W.char x g

private theorem orbit_gram (W : Frame G) (p : Law G) :
    (orbit W p)ᵀ * orbit W p = diagonal (fun x => p.val x * Fintype.card G) := by
  ext x y
  calc
    _ = (Real.sqrt (p.val x) * Real.sqrt (p.val y)) * ∑ g, W.char x g * W.char y g := by
      simp only [orbit,Matrix.mul_apply,transpose_apply,of_apply,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [W.gram,diagonal_apply]
      by_cases h : x = y
      · subst y
        rw [ite_eq_left rfl,ite_eq_left rfl,← sq,Real.sq_sqrt (nn p x)]
      simp [h]

/-- Precisely the positive masses give nonzero orthogonal columns. -/
theorem orbit_rank (W : Frame G) (p : Law G) :
    (orbit W p).rank = (supp p).card := by
  rw [← Matrix.rank_transpose_mul_self,orbit_gram,Matrix.rank_diagonal,← Fintype.card_coe]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight fun x => ?_
  have h : (Fintype.card G:ℝ) ≠ 0 := by positivity
  simp only [mem_supp,mul_ne_zero_iff]
  exact ⟨fun hx => (nn p x).lt_iff_ne'.mpr hx.1, fun hx => ⟨hx.ne',h⟩⟩

theorem rank_entropy (W : Frame G) (p : Law G) :
    H p ≤ Real.log ((orbit W p).rank : ℝ) := by
  rw [orbit_rank]
  exact entropy_supp p (Finset.Subset.refl _)

/-- The logarithmic cost of restricting to the range equals the
logarithm of the number of preimages of any element of that range. -/
theorem retained (A : Cube n →ₗ[ZMod 2] Cube n) :
    Real.log ((Fintype.card (Cube n):ℝ) / Fintype.card (LinearMap.range A)) =
      Real.log (Fintype.card (LinearMap.ker A):ℝ) := by
  have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker A)
  rw [Nat.card_congr A.quotKerEquivRange.toEquiv] at h
  simp only [Nat.card_eq_fintype_card] at h
  rw [h,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

end LogRank.Fork
