import FiberSpectrum
import Mathlib.Tactic.Linarith

noncomputable section
namespace TraceLimit
open Matrix Finset Equiv

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}


variable {B : Type*} [CommRing B] [IsAddTorsionFree B]
  {e z w : B} {A : Type*} [Ring A] {a c s t : A}

theorem topBlock (hw : w*w = 0) (ht : z^(n+1) = 0)
    (hz : z^n * w * e ≠ 0) :
    (z+w)^((n+1)+1) = 0 ∧ (z+w)^(n+1)*e ≠ 0 := by
  constructor
  · rw [markedPow hw,pow_succ z (n+1),ht]
    simp
  · rw [markedPow hw,ht,zero_add,mul_assoc,mul_assoc,
      show (n:B)+1 = ((n+1:ℕ):B) by simp]
    apply integralWeight (Nat.succ_ne_zero n)
    rw [←mul_assoc]
    exact hz

omit [DecidableEq ι] in
theorem wholeRank (D : Matrix ι ι R) (m : R →+ B)
    (hr : Fintype.card ι ≠ 0) (he : e*e = 0)
    (τ : A →+ B)
    (ha : a*a = 0) (hs : s*s = 0) (has : a*s = -(s*a))
    (hac : a*c = -(c*a)) (htc : a*t = -(t*a)) (hsc : s*c = -(c*s)) (hst : s*t = -(t*s))
    (hat : τ (a*t) = 0) (hsc' : τ (s*c) = 0) (hst' : τ (s*t) = Fintype.card ι *e)
    (hw : w*w = 0) (ht : z^257 = 0) (hz : z^256 * w * e ≠ 0)
    (htrace : τ (a*c) = z+w)
    (readout : m (D.trace ^ 258) = τ ((a+s)*(c+t)) ^ 258)
    (exactness : ((a+s)*(c+t))*((a+s)*(c+t)) = 0 → dead D m 258) :
    258 ≤ Fintype.card ι := by
  have h := topBlock (n := 256) hw ht hz
  rw [← htrace] at h
  exact rankBound (n := 257) D m hr he τ ha hs has hac htc hsc hst hat hsc' hst'
    h.1 h.2 readout exactness

theorem surfaceFloor {r a b p v N : ℕ} (ha : 257+a ≤ r) (hb : 257+b ≤ r)
    (hp : p ≤ a)
    (hu : 257+a+b ≤ r+p)
    (χ : 2*r+v = N+a+b) (gap : (257+a = r ∧ 257+b = r ∧ p = a ∧ v = 0) → 258+a ≤ r) :
    515 ≤ N := by omega

end TraceLimit
