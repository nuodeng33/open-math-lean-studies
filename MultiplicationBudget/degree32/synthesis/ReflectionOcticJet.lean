import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Tactic.Ring

namespace MF25.ReflectionOcticJet

open Polynomial

variable {R : Type*} [CommRing R]

/-- Eliminate the common error y without inverting either coefficient. -/
theorem elimination (d : ℕ) (z y A B C D : R) :
    B*(z^d*C + y*D) - D*(z^(d+1)*A + y*B) = z^d*(B*C - z*(A*D)) := by
  ring

/-- A nonzero z in the prime ideal cannot support residuals of these orders
when the first linear coefficient and the second leading term survive reduction. -/
theorem no_common_zero [IsDomain R] {I : Ideal R} (hi : I.IsPrime)
    {d : ℕ} {z y A B C D : R} (hz : z ∈ I) (hn : z ≠ 0)
    (hb : B ∉ I) (hc : C ∉ I)
    (hf : 0 = z^(d+1)*A + y*B) (hg : 0 = z^d*C + y*D) : False := by
  have he := elimination d z y A B C D
  rw [← hf, ← hg, mul_zero, mul_zero, sub_self] at he
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero d hn))
  exact hi.mul_notMem hb hc (eq.symm ▸ I.mul_mem_right (A*D) hz)

/-- Evaluate the quotient of p - p(h) by X - h at k. At h the same quotient
evaluates to the derivative, even if k = h. -/
theorem divided_difference (I : Ideal R) (p : R[X]) (k h : R) (hkh : k-h ∈ I) :
    ∃ B : R, p.eval k - p.eval h = (k-h)*B ∧ B - (derivative p).eval h ∈ I := by
  obtain ⟨q, hq⟩ := (show X - C h ∣ p - C (p.eval h) from
    X_sub_C_dvd_sub_C_eval)
  have hd := congrArg (fun f : R[X] => (derivative f).eval h) hq
  simp [derivative_mul] at hd
  refine ⟨q.eval k, ?_, ?_⟩
  · simpa using congrArg (fun f : R[X] => f.eval k) hq
  · rw [hd]
    obtain ⟨r, hr⟩ := sub_dvd_eval_sub k h q
    rw [hr]
    exact I.mul_mem_right r hkh

/-- Apply the order obstruction directly to two polynomials and a candidate
root k congruent to the truncated approximation h. -/
theorem no_common_root [IsDomain R] {I : Ideal R} (hi : I.IsPrime)
    {d : ℕ} {z k h A C : R} {p q : R[X]} (hz : z ∈ I) (hn : z ≠ 0)
    (hkh : k-h ∈ I) (hp : p.eval h = z^(d+1)*A) (hq : q.eval h = z^d*C)
    (hb : (derivative p).eval h ∉ I) (hc : C ∉ I)
    (hf : p.eval k = 0) (hg : q.eval k = 0) : False := by
  obtain ⟨B, hB, hBI⟩ := divided_difference I p k h hkh
  obtain ⟨D, hD, _⟩ := divided_difference I q k h hkh
  have hb' : B ∉ I := by
    intro hm
    exact hb (by simpa using I.sub_mem hm hBI)
  apply no_common_zero (d := d) (y := k-h) (A := A) (D := D) hi hz hn hb' hc
  · rw [← hp, ← hB, add_sub_cancel, hf]
  · rw [← hq, ← hD, add_sub_cancel, hg]

#print axioms elimination
#print axioms no_common_zero
#print axioms divided_difference
#print axioms no_common_root

end MF25.ReflectionOcticJet
