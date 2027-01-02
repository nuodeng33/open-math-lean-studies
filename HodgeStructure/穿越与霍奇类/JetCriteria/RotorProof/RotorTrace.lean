import RotorSwap

noncomputable section
namespace Rotor
open Matrix

variable {R I D : Type*} [Field R] [StarRing R] [LinearOrder I] [Fintype D] [DecidableEq D]
 [CharZero R]

namespace Block
variable (b : Block I D R)

omit [LinearOrder I] [StarRing R] in
theorem vanish (C M : Matrix D D R) (s : C * C = -1) (a : M * C = -(C * M)) :
    trace M = 0 := by
  have h := trace_mul_cycle C M C
  rw [Matrix.mul_assoc, a, Matrix.mul_neg, ← Matrix.mul_assoc, s] at h
  simp only [Matrix.neg_mul, Matrix.one_mul, neg_neg, trace_neg] at h
  have e : (2:R) * trace M = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp e).resolve_left (by exact two_ne_zero)

theorem cross {s t : Finset I} (hs : Even s.card) (ht : Even t.card) (i : I)
    (h : i ∈ s) (k : i ∉ t) : trace ((b.word s)ᴴ * b.word t) = 0 := by
  have X := congrArg (fun Z : Matrix D D R => Zᴴ) (b.sign i s hs)
  simp only [ite_eq_left h, conjTranspose_mul, conjTranspose_neg, b.skew,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg] at X
  have Y := b.sign i t ht
  rw [ite_eq_right k] at Y
  apply vanish (b.c i) _ (b.square i)
  rw [Matrix.mul_assoc, ← Y, ← Matrix.mul_assoc, neg_eq_iff_eq_neg.mp X,
    Matrix.neg_mul, Matrix.mul_assoc]

theorem gram (s t : Finset I) (hs : Even s.card) (ht : Even t.card) :
    trace ((b.word s)ᴴ * b.word t) = if s = t then (Fintype.card D : R) else 0 := by
  by_cases p : s = t
  · subst t
    rw [ite_eq_left rfl, word, b.unitary, trace_one]
  rw [ite_eq_right p]
  by_cases e : s ⊆ t
  · obtain ⟨i, h, k⟩ := Finset.not_subset.mp (show ¬ t ⊆ s from
      fun q => p (Finset.Subset.antisymm e q))
    have g := congrArg star (b.cross ht hs i h k)
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, star_zero] at g
    exact g
  · obtain ⟨i, h, k⟩ := Finset.not_subset.mp e
    exact b.cross hs ht i h k

end Block
end Rotor