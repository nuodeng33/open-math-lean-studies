module

public import AResultant.Powers
public import AResultant.Orders
public import Mathlib.Tactic.Ring

/-! A-QUADRIC-INFINITY §2. Distinct common roots force a double factor of the resultant. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]

theorem two_common_roots (f g : R[X]) (hf : f.natDegree ≤ 6) (hg : g.natDegree ≤ 5)
    (c u v b : R) (hb : (u-v)*b = 1)
    (hfu : c ∣ f.eval u) (hgu : c ∣ g.eval u)
    (hfv : c ∣ f.eval v) (hgv : c ∣ g.eval v) :
    c^2 ∣ resultant f g 6 5 := by
  let q : I → R := fun j => (powers u j - powers v j) * b
  have hu := rows_vanish f g hf hg c u hfu hgu
  have hv := rows_vanish f g hf hg c v hfv hgv
  rw [← det_rows]
  refine double_factor (rows f g) c (a := 0) (b := 1) (by decide) (powers u) q ?_ ?_ ?_ hu ?_
  · simp [powers]
  · simpa [q, powers] using hb
  · simp [q, powers]
  · intro i
    have hq : combination (rows f g) q i =
        (combination (rows f g) (powers u) i - combination (rows f g) (powers v) i) * b := by
      unfold combination
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [q, smul_eq_mul]
      ring
    rw [hq]
    exact dvd_mul_of_dvd_left (dvd_sub (hu i) (hv i)) _

namespace Pencil
variable {K : Type*} [Field K] (p : Pencil K)

theorem repeated_l_of_two_roots (l u v : K) (huv : u ≠ v)
    (hfu : (p.f.eval (C u)).eval l = 0) (hgu : (p.g.eval (C u)).eval l = 0)
    (hfv : (p.f.eval (C v)).eval l = 0) (hgv : (p.g.eval (C v)).eval l = 0) :
    (X - C l)^2 ∣ p.res := by
  refine two_common_roots p.f p.g p.f_le p.g_le (X - C l) (C u) (C v) (C ((u-v)⁻¹)) ?_
    (dvd_iff_isRoot.mpr hfu) (dvd_iff_isRoot.mpr hgu)
    (dvd_iff_isRoot.mpr hfv) (dvd_iff_isRoot.mpr hgv)
  rw [← C_sub, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.mpr huv), C_1]

theorem eval_derivative_of_square_dvd {r : K[X]} {l : K} (h : (X - C l)^2 ∣ r) :
    r.eval l = 0 ∧ r.derivative.eval l = 0 := by
  obtain ⟨w, rfl⟩ := h
  simp [pow_two, derivative_mul]

theorem unique_common_root (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (l u v : K) (hc0 : p.c.eval l ≠ 0)
    (hsimple : p.Q.eval l = 0 → p.Q.derivative.eval l ≠ 0)
    (hfu : (p.f.eval (C u)).eval l = 0) (hgu : (p.g.eval (C u)).eval l = 0)
    (hfv : (p.f.eval (C v)).eval l = 0) (hgv : (p.g.eval (C v)).eval l = 0) : u = v := by
  by_contra huv
  obtain ⟨he, hd⟩ := eval_derivative_of_square_dvd
    (p.repeated_l_of_two_roots l u v huv hfu hgu hfv hgv)
  have hn : p.c.eval l ^ 8 ≠ 0 := pow_ne_zero _ hc0
  rw [p.factorization h hc, eval_mul, eval_pow] at he
  have hQ := (mul_eq_zero.mp he).resolve_left hn
  rw [p.factorization h hc, derivative_mul, eval_add, eval_mul, eval_mul,
    eval_pow, hQ, mul_zero, zero_add] at hd
  exact hsimple hQ ((mul_eq_zero.mp hd).resolve_left hn)

end Pencil
end
end MultiplicationBudget.AResultant
