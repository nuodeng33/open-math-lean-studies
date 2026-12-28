module

public import AResultant.Count
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace MultiplicationBudget.AResultant.Regular
open Polynomial Matrix
noncomputable section
variable {R : Type*} [CommRing R]

def derivativePowers (u : R) (j : I) : R := (j.val : R)*u^(j.val-1)

theorem derivative_powers_identity (p : R[X]) (u : R) (hp : p.natDegree<11) :
    (∑ j : I, derivativePowers u j • p.coeff j.val) = p.derivative.eval u := by
  rw [derivative_eval,p.sum_over_range' (fun n => by simp) 11 hp,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [derivativePowers,smul_eq_mul]
  ring

theorem derivative_rows_vanish (f g : R[X]) (hf : f.natDegree≤6) (hg : g.natDegree≤5)
    (c u : R) (h0 : c∣f.eval u) (h1 : c∣g.eval u)
    (hdf : c∣f.derivative.eval u) (hdg : c∣g.derivative.eval u) :
    ∀ i, c ∣ combination (rows f g) (derivativePowers u) i := by
  intro i
  unfold combination
  induction i using Fin.addCases with
  | left i =>
    simp_rw [rows_left,coeff_shift _ hf]
    have ht : (f * X^i.val).natDegree < 11 := by
      apply lt_of_le_of_lt natDegree_mul_le
      have hb := natDegree_X_pow_le (R:=R) i.val
      omega
    rw [derivative_powers_identity _ _ ht,derivative_mul,eval_add,eval_mul,eval_mul]
    exact dvd_add (dvd_mul_of_dvd_left hdf _) (dvd_mul_of_dvd_left h0 _)
  | right i =>
    simp_rw [rows_right,coeff_shift _ hg]
    have ht : (g * X^i.val).natDegree < 11 := by
      apply lt_of_le_of_lt natDegree_mul_le
      have hb := natDegree_X_pow_le (R:=R) i.val
      omega
    rw [derivative_powers_identity _ _ ht,derivative_mul,eval_add,eval_mul,eval_mul]
    exact dvd_add (dvd_mul_of_dvd_left hdg _) (dvd_mul_of_dvd_left h1 _)

theorem double_common_root (f g : R[X]) (hf : f.natDegree≤6) (hg : g.natDegree≤5)
    (c u : R) (h0 : c∣f.eval u) (h1 : c∣g.eval u)
    (hdf : c∣f.derivative.eval u) (hdg : c∣g.derivative.eval u) :
    c^2∣resultant f g 6 5 := by
  rw [←det_rows]
  refine double_factor (rows f g) c (a:=0) (b:=1) (by decide) (powers u) (derivativePowers u) ?_ ?_ ?_
    (rows_vanish f g hf hg c u h0 h1) (derivative_rows_vanish f g hf hg c u h0 h1 hdf hdg)
  · simp [powers]
  · norm_num [derivativePowers]
  · simp [derivativePowers]

variable {K : Type*} [Field K]

theorem resultant_simple_exclusion (p : Pencil K) (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (l : K) (hc0 : p.c.eval l≠0) (hsep : p.Q.Separable) (hdiv : (X-C l)^2∣p.res) : False := by
  obtain ⟨he,hd⟩ := Pencil.eval_derivative_of_square_dvd hdiv
  have hn : p.c.eval l^8≠0 := pow_ne_zero _ hc0
  rw [p.factorization h hc,eval_mul,eval_pow] at he
  have hQ := (mul_eq_zero.mp he).resolve_left hn
  rw [p.factorization h hc,derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,hQ,mul_zero,zero_add] at hd
  exact (Pencil.coprime_eval_ne_zero hsep hQ) ((mul_eq_zero.mp hd).resolve_left hn)

theorem vertical_exclusion (p : Pencil K) (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (l u : K) (hc0 : p.c.eval l≠0) (hsep : p.Q.Separable) (hfu : p.common l u)
    (hdf : (p.f.derivative.eval (C u)).eval l=0) (hdg : (p.g.derivative.eval (C u)).eval l=0) : False := by
  apply resultant_simple_exclusion p h hc l hc0 hsep
  exact double_common_root p.f p.g p.f_le p.g_le (X-C l) (C u)
    (dvd_iff_isRoot.mpr hfu.1) (dvd_iff_isRoot.mpr hfu.2)
    (dvd_iff_isRoot.mpr hdf) (dvd_iff_isRoot.mpr hdg)

end
end MultiplicationBudget.AResultant.Regular
