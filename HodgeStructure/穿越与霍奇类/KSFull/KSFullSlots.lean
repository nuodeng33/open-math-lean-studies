import KSFullSlot

namespace KSFull
open Finset

/-- Collect the terms with one pair, with two pairs in one channel,
or with two distinct channels contributing one pair each. -/
def d2 (A X0 : Q4) (a b : W) :=
  2 * (A.det^3 * (∑ j, border2 A X0 j a b))

def split4 (d : ℤ) (q : R → Pairing W) (a b c e : W) :=
  d^2 * both (q 0) (q 1) a b c e +
  d^2 * both (q 0) (q 2) a b c e +
  d^2 * both (q 0) (q 3) a b c e +
  d^2 * both (q 1) (q 2) a b c e +
  d^2 * both (q 1) (q 3) a b c e +
  d^2 * both (q 2) (q 3) a b c e

def d4 (A X0 : Q4) (a b c e : W) :=
  2^2 * (A.det^3 * (∑ j, border4 A X0 j a b c e) +
     split4 A.det (border2 A X0) a b c e)

theorem scaled (t : ℤ) (p q : Pairing W) (a b c d : W) :
    t^2 * both p q a b c d =
    both (fun u v => t * p u v) (fun u v => t * q u v) a b c d := by
  unfold both
  ring

theorem splitGood (A X0 : Q4) (i j : R) (a b c d : W) :
    A.det^2 * both (border2 A X0 i) (border2 A X0 j) a b c d =
    A.det^2 * both (fq i (K A X0)) (fq j (K A X0)) a b c d := by
  rw [scaled,scaled]
  simp only [borderTwo]

theorem assemble2 (A X0 : Q4) (a b : W) :
    d2 A X0 a b = 2 * (A.det^3 * qform (K A X0) a b) := by
  have h : A.det^3 = A.det^2 * A.det := by ring
  simp only [d2,h,mul_assoc,mul_sum,borderTwo]
  rw [← slotSum]
  simp only [mul_sum]

theorem expand4 (h : I → ℤ) (t : ℤ) (a b c d : W) :
    t^2 * (∑ j, square (fq j h) a b c d) +
    split4 t (fun j => fq j h) a b c d =
    t^2 * square (qform h) a b c d := by
  have hq : qform h = (fun u v => ∑ j, fq j h u v) :=
    funext fun a => funext fun b => (slotSum h a b).symm
  rw [hq]
  simp only [square,both,split4,Fin.sum_univ_four]
  ring

theorem assemble4 (A X0 : Q4) (a b c d : W) :
    d4 A X0 a b c d = 2^2 * (A.det^2 * square (qform (K A X0)) a b c d) := by
  rw [d4, ← expand4]
  have h : A.det^3 * (∑ j, border4 A X0 j a b c d) =
            A.det^2 * (∑ j, square (fq j (K A X0)) a b c d) := by
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ', mul_assoc,borderFour,←mul_assoc,sq]
  rw [h]
  simp only [split4,splitGood]

end KSFull
