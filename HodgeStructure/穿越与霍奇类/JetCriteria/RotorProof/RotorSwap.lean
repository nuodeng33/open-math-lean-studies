import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Ring.Parity

noncomputable section
namespace Rotor
open Matrix

variable {R I D : Type*} [Field R] [StarRing R] [LinearOrder I] [Fintype D] [DecidableEq D]

structure Block (I D R : Type*) [Fintype D] [DecidableEq D] [Field R] [StarRing R] where
  c : I → Matrix D D R
  square : ∀ i, c i * c i = -1
  anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)
  skew : ∀ i, (c i)ᴴ = -c i

namespace Block
variable (b : Block I D R)

def code (l : List I) := (l.map b.c).prod
def word (s : Finset I) := b.code (s.sort (· ≤ ·))

omit [LinearOrder I] in
theorem unitary (l : List I) : (b.code l)ᴴ * b.code l = 1 := by
  induction l with
  | nil => simp [code]
  | cons i l ih =>
    change (b.c i * b.code l)ᴴ * (b.c i * b.code l) = 1
    rw [conjTranspose_mul, b.skew, Matrix.mul_assoc, ← Matrix.mul_assoc (-b.c i),
      Matrix.neg_mul, b.square, neg_neg, Matrix.one_mul]
    exact ih

theorem swap (i : I) (l : List I) (h : l.Nodup) :
    b.c i * b.code l =
      ((if i ∈ l then -1 else 1 : R) * (-1)^l.length) • (b.code l * b.c i) := by
  induction l with
  | nil => simp [code]
  | cons j l ih =>
    have p := List.nodup_cons.mp h
    have f : b.code (j :: l) = b.c j * b.code l := rfl
    rw [f, List.length_cons, pow_succ, ← Matrix.mul_assoc]
    by_cases e : i = j
    · subst j
      rw [ite_eq_left List.mem_cons_self, Matrix.mul_assoc, ih p.2, ite_eq_right p.1,
         Matrix.mul_smul, ← Matrix.mul_assoc, one_mul, mul_neg_one, neg_one_mul, neg_neg]
      rw [ih p.2, ite_eq_right p.1, one_mul]
    · rw [b.anti _ _ e, Matrix.neg_mul, Matrix.mul_assoc, ih p.2, Matrix.mul_smul,
        ← Matrix.mul_assoc, mul_neg_one, mul_neg, neg_smul]
      simp only [List.mem_cons, e, false_or]

theorem sign (i : I) (s : Finset I) (h : Even s.card) :
    b.c i * b.word s = if i ∈ s then -(b.word s * b.c i) else b.word s * b.c i := by
  unfold word
  rw [b.swap _ _ (s.sort_nodup _), Finset.length_sort, h.neg_one_pow, mul_one]
  by_cases u : i ∈ s <;> simp [u]

end Block
end Rotor
