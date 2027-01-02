import FreeRowKernel
import Mathlib.Algebra.Polynomial.Div

namespace FreeRow

theorem doublePow {A : Type*} [AddCommGroup A]
    (half : ∀ x : A, ∃ y : A, y + y = x) (e : ℕ) (a : A) :
    ∃ x : A, (2^e : ℕ) • x = a := by
  induction e generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ e ih =>
    obtain ⟨y,rfl⟩ := half a
    obtain ⟨x,h⟩ := ih y
    exact ⟨x, by rw [pow_succ', mul_smul, h, two_smul]⟩

namespace Table

variable {U V H A R O : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup R] [AddCommGroup O]
    (t : Table U V H A R O)

open Polynomial
variable {t} (f : Face t)

/-- Projective bundle description of the input. The variable X is the
    auxiliary hyperplane and a comes from the first factor. -/
structure Project (K : Type*) [CommRing K] where
  a : K
  d : ℕ
  k : ℕ
  nil : (-a)^(d+1) = 0
  chart : K[X] →+ U
  covers : Function.Surjective chart
  relation : ∀ p, chart p = 0 ↔ X^(d+1) ∣ p
  cup : ∀ p, f.h (chart p) = (2^k : ℕ) • chart ((X - C (-a)) * p)

variable {f} {K : Type*} [CommRing K] (p : Project f K)

theorem eval_zero (z : K[X]) (hz : p.chart z = 0) : z.eval (-p.a) = 0 := by
  obtain ⟨w, hw⟩ := (p.relation z).mp hz
  rw [hw, eval_mul, eval_pow, eval_X, p.nil, zero_mul]

theorem span_one (z : K[X]) : ∃ u, f.h u = p.chart ((X-C (-p.a))*z) := by
  obtain ⟨u,hu⟩ := doublePow f.double p.k (p.chart z)
  obtain ⟨w,rfl⟩ := p.covers u
  have hz : p.chart ((2^p.k : ℕ) • w - z) = 0 := by
    rw [map_sub, map_nsmul, hu, sub_self]
  have hh := (p.relation _).mpr
    (dvd_mul_of_dvd_right ((p.relation _).mp hz) (X - C (-p.a)))
  rw [mul_sub, map_sub, mul_smul_comm, map_nsmul] at hh
  exact ⟨p.chart w, (p.cup w).trans (sub_eq_zero.mp hh)⟩

theorem read_zero (z : K[X]) :
    (∃ u, f.h u = p.chart z) ↔ z.eval (-p.a) = 0 := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := p.covers u
    rw [p.cup] at hu
    have H := congrArg (fun a => a - p.chart z) hu
    rw [← map_nsmul, ← map_sub, sub_self] at H
    have hz := eval_zero p _ H
    rw [eval_sub, nsmul_eq_mul, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, mul_zero, zero_sub, neg_eq_zero] at hz
    exact hz
  · intro hz
    have dv : X - C (-p.a) ∣ z := dvd_iff_isRoot.mpr hz
    obtain ⟨w,rfl⟩ := dv
    exact span_one p w

end Table
end FreeRow
