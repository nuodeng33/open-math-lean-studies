module

public import StructureCompetition.PencilSelection.AllTargets

/-!
# The Laurent quotient rescales one drop at a time

PAIR-OBSTRUCTION.md §§2–3. Degree weights of the two ratios and the
serial determinant follow from the triangular quotient recursion.
All needed rows lie strictly below the degree cutoff.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {s : ℝ} {P : Prefix} {F G : ℝ[X]} {m n : ℕ}

theorem dilate_drop (hs : s ≠ 0) (h : n ≤ m) (p : ℝ[X]) :
    (dilate s m p).coeff (revAt m n) = s^n*p.coeff (revAt m n) := by
  rw [revAt_le h,dilate_coeff hs (Nat.sub_le ..),Nat.sub_sub_self h]

theorem WeakRecipe.ratio (h : WeakRecipe P F G) (hs : s ≠ 0) (n : ℕ) (hn : n ≤ 20) :
    ratioAt (dilate s 24 F) (dilate s 20 G) n = s^n*ratioAt F G n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [(h.scale hs).standard.recur,h.standard.recur,dilate_drop hs (by omega : n ≤ 24),
      mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have ht := Finset.mem_range.mp hi
    rw [ih i ht (by omega),dilate_drop hs (by omega : n-i ≤ 20)]
    conv_rhs =>
      lhs
      rw [← Nat.add_sub_cancel' ht.le, pow_add]
    ring

def RatioScales (s : ℝ) (r q : ℕ → ℝ) : Prop := ∀ n ≤ 11, q n = s^n*r n

variable {r q : ℕ → ℝ}

theorem RatioScales.alpha (h : RatioScales s r q) (hs : s ≠ 0) :
    alphaQ q = s^2*alphaQ r := by
  simp only [alphaQ,h 2 (by decide),h 3 (by decide),h 6 (by decide),
    h 7 (by decide),h 9 (by decide)]
  field_simp

theorem RatioScales.beta (h : RatioScales s r q) (hs : s ≠ 0) :
    betaQ q = s^3*betaQ r := by
  simp only [betaQ,h 2 (by decide),h 3 (by decide),h 6 (by decide),
    h 7 (by decide),h 9 (by decide)]
  field_simp

theorem RatioScales.paired (h : RatioScales s r q) (hs : s ≠ 0) (u v k m : ℝ) :
    pairedMinor q (s^2*u) (s^3*v) (s^9*k) (s^5*m) = s^18*pairedMinor r u v k m := by
  simp only [pairedMinor,threeMinor,h.alpha hs,h.beta hs,h 2 (by decide),h 3 (by decide),
    h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),
    h 10 (by decide),h 11 (by decide)]
  ring

end
end StructureCompetition.PencilSelection
