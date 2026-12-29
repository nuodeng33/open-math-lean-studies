import FiberOdd
import Mathlib.Algebra.Group.Torsion

noncomputable section
namespace TraceLimit
open Matrix Finset Equiv

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}


variable {B : Type*} [CommRing B] [IsAddTorsionFree B]
  {e z : B} {r : ℕ}

theorem integralWeight (hr : r ≠ 0) (hz : z ≠ 0) :
    (r:B) * z ≠ 0 := by
  rw [← nsmul_eq_mul]
  exact mt (nsmul_eq_zero_iff_right hr).mp hz

theorem markedNonzero (hr : r ≠ 0) (he : e*e = 0)
    (ht : z^(n+1) = 0) (hz : z^n * e ≠ 0) :
    (z + r*e)^(n+1) ≠ 0 := by
  have h : ((r:B)*e)*(r*e) = 0 := by rw [mul_mul_mul_comm,he,mul_zero]
  rw [markedPow h,ht,zero_add,show ((n:B)+1) * z^n * (r*e) =
    ((n+1:ℕ):B) * ((r:B) * (z^n*e)) by push_cast; ring]
  exact integralWeight (Nat.succ_ne_zero n) (integralWeight hr hz)

variable {A : Type*} [Ring A] {a c s t : A}

def dead (D : Matrix ι ι R) (m : R →+ B) (n : ℕ) :=
  ∀ (σ : Perm (Fin n)) (i j : Fin n) (_ : σ i = j) (hij : i ≠ j),
    m (shorten D (D*D) σ i j hij) = 0

omit [DecidableEq ι] in
theorem rankBound (D : Matrix ι ι R) (m : R →+ B)
    (hr : Fintype.card ι ≠ 0) (he : e*e = 0)
    (τ : A →+ B)
    (ha : a*a = 0) (hs : s*s = 0) (has : a*s = -(s*a))
    (hac : a*c = -(c*a)) (htc : a*t = -(t*a)) (hsc : s*c = -(c*s)) (hst : s*t = -(t*s))
    (hat : τ (a*t) = 0) (hsc' : τ (s*c) = 0) (hst' : τ (s*t) = Fintype.card ι *e)
    (ht : τ (a*c)^(n+1) = 0) (hz : τ (a*c)^n * e ≠ 0)
    (readout : m (D.trace ^ (n+1)) = τ ((a+s)*(c+t)) ^ (n+1))
    (exactness : ((a+s)*(c+t))*((a+s)*(c+t)) = 0 → dead D m (n+1)) :
    n+1 ≤ Fintype.card ι := by
  by_contra! h
  have hc := overSize D m h (exactness (oddSquare ha hs has hac htc hsc hst))
  rw [readout,oddTrace τ hat hsc' hst'] at hc
  exact markedNonzero hr he ht hz hc

end TraceLimit
