module

public import LogRank.ArcBandSpectral

/-! Nested orthogonal projections and the block triangular truncation of a matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Matrix Finset PairBand
open scoped Classical

structure Flag (I : Type) [Fintype I] where
  atLevel : ℕ → Matrix I I ℝ
  ortho : ∀ j, Ortho (atLevel j)
  nested : ∀ {j m}, j ≤ m → atLevel m * atLevel j = atLevel j
  start : atLevel 0 = 0

namespace Flag

variable {I J : Type} [Fintype I] [Fintype J]
    (F : Flag I) (H : Flag J) (A : Matrix I J ℝ) {a b j m : ℕ}

theorem nested' (h : j ≤ m) : F.atLevel j * F.atLevel m = F.atLevel j := by
  have he := congrArg Matrix.transpose (F.nested h)
  rwa [transpose_mul,(F.ortho _).symm,(F.ortho _).symm] at he

def span (a b : ℕ) := F.atLevel b - F.atLevel a

theorem ortho_span (h : a ≤ b) : Ortho (F.span a b) := by
  refine ⟨by rw [span,transpose_sub,(F.ortho _).symm,(F.ortho _).symm],?_⟩
  rw [span,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(F.ortho _).sq,F.nested h,F.nested' h,
    (F.ortho _).sq,sub_self,sub_zero]

theorem above (h : a ≤ j) (g : b ≤ j) : F.atLevel j * F.span a b = F.span a b := by
  rw [span,Matrix.mul_sub,F.nested g,F.nested h]

theorem above' (h : a ≤ j) (g : b ≤ j) : F.span a b * F.atLevel j = F.span a b := by
  rw [span,Matrix.sub_mul,F.nested' g,F.nested' h]

theorem below (h : j ≤ a) (g : j ≤ b) : F.atLevel j * F.span a b = 0 := by
  rw [span,Matrix.mul_sub,F.nested' g,F.nested' h,sub_self]

theorem below' (h : j ≤ a) (g : j ≤ b) : F.span a b * F.atLevel j = 0 := by
  rw [span,Matrix.sub_mul,F.nested g,F.nested h,sub_self]

def triangle (a n : ℕ) :=
  ∑ i ∈ Finset.range n, F.span (a+i) (a+i+1) * A * H.span a (a+i+1)

theorem left_keep (a n : ℕ) :
    F.atLevel (a+n) * F.triangle H A a n = F.triangle H A a n := by
  rw [triangle,Matrix.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,F.above (by omega) (by omega)]

theorem right_keep (a n : ℕ) :
    F.triangle H A a n * H.atLevel (a+n) = F.triangle H A a n := by
  rw [triangle,Matrix.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Matrix.mul_assoc,H.above' (by omega) (by omega)]

theorem left_kill (a n : ℕ) : F.atLevel a * F.triangle H A a n = 0 := by
  rw [triangle,Matrix.mul_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,F.below (by omega) (by omega),
    Matrix.zero_mul,Matrix.zero_mul]

theorem right_kill (a n : ℕ) : F.triangle H A a n * H.atLevel a = 0 := by
  rw [triangle,Matrix.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_assoc,H.below' le_rfl (by omega),Matrix.mul_zero]

end Flag
end LogRank.Square.Fast.Arc
