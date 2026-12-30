import ConicLinear

namespace Conic
open MvPolynomial Finset
noncomputable section
variable {I K : Type*} [Field K]

def bent (Q : MvPolynomial I K) : Prop :=
  eval (fun _ => 0) Q = 0 ∧
    ∃ u v : I → K, eval (fun i => u i + v i) Q ≠ eval u Q + eval v Q

def seen (l : Linear I K) := l.a ≠ 0 ∨ l.b ≠ 0 ∨ ∃ i, l.c i ≠ 0

variable [Fintype I]

theorem detect {Q : MvPolynomial I K} (hq : bent Q)
    {l : Linear I K} (hl : seen l) : restriction Q l ≠ 0 := by
  intro h
  have e (z : I → K) := eval_restriction Q l z
  simp only [h,map_zero] at e
  have a : l.a = 0 := by
    have e0 := e (fun _ => 0)
    rw [hq.1] at e0
    simpa using e0.symm
  have line (u : I → K) : l.b * eval u Q = ∑ i, l.c i*u i := by
    have t := (e u).symm
    rw [a,zero_sub] at t
    exact (neg_add_eq_zero.mp t)
  have b : l.b = 0 := by
    by_contra he
    obtain ⟨u,v,bad⟩ := hq.2
    apply bad
    apply mul_left_cancel₀ he
    rw [mul_add, line, line, line]
    simp [mul_add,sum_add_distrib]
  rcases hl with ha|hb|⟨i,hi⟩
  · exact ha a
  · exact hb b
  · classical
    apply hi
    have t := line (fun j => if j=i then 1 else 0)
    simpa [b] using t.symm

end
end Conic
