import ConicChart
namespace Conic
open MvPolynomial Finset
noncomputable section
variable {I : Type*} {R : Type*} [CommRing R]

structure Linear (I R : Type*) where
  a : R
  b : R
  c : I → R

variable [Fintype I]

def tail (l : Linear I R) : MvPolynomial I R :=
  ∑ i, C (l.c i)*X i

def linear (l : Linear I R) : MvPolynomial (More I) R :=
  C l.a * X none + C l.b * X (some none) + rename rest (tail l)

def restriction (Q : MvPolynomial I R) (l : Linear I R) :=
  C l.a - C l.b * Q + tail l

theorem put_linear (Q : MvPolynomial I R) (l : Linear I R) :
    put Q 1 0 (linear l) = restriction Q l := by
  rw [linear, map_add, put_rest]
  simp [put,point,restriction,sub_eq_add_neg]

def residue (p : ℕ) (l : Linear I ℤ) : Linear I (ZMod p) :=
  ⟨l.a,l.b,fun i => l.c i⟩

theorem reduce_linear (p : ℕ) (l : Linear I ℤ) :
    reduce p (linear l) = linear (residue p l) := by
  simp [linear,tail,residue,reduce]

theorem eval_restriction (Q : MvPolynomial I R) (l : Linear I R) (u : I → R) :
    eval u (restriction Q l) = l.a - l.b * eval u Q + ∑ i, l.c i * u i := by
  simp [restriction,tail]

end
end Conic
