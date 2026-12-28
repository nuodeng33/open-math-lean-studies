module

public import MeanPair.Tests
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Reverse

/-! MEAN-PAIR. Truncations of quotients in the coordinate X⁻¹ and their first omitted coefficients. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

abbrev PS := PowerSeries ℝ

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

def reverseAt (n : ℕ) (p : ℝ[X]) : PS := (reflect n p : ℝ[X])

lemma reverse_coeff (hi : i ≤ n) (p : ℝ[X]) :
    PowerSeries.coeff i (reverseAt n p) = p.coeff (n-i) := by
  rw [reverseAt,coeff_coe,coeff_reflect,revAt_le hi]

lemma reverse_top (hp : Top n p) : PowerSeries.constantCoeff (reverseAt n p) = 1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,reverse_coeff (Nat.zero_le _),Nat.sub_zero,hp.coeff]

lemma reverse_mul (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    reverseAt (m+n) (p*q) = reverseAt m p * reverseAt n q := by
  rw [reverseAt,reflect_mul _ _ hp hq,Polynomial.coe_mul]
  rfl

lemma reverse_sub (p q : ℝ[X]) (n : ℕ) :
    reverseAt n (p-q) = reverseAt n p - reverseAt n q := by
  rw [reverseAt,reflect_sub,Polynomial.coe_sub]
  rfl

lemma reverse_dvd (h : p.natDegree+i ≤ n) :
    PowerSeries.X^i ∣ reverseAt n p := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  rw [reverse_coeff (by omega : j ≤ n)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma reverse_after (hp : p.natDegree ≤ n) (h : n < i) :
    PowerSeries.coeff i (reverseAt n p) = 0 := by
  rw [reverseAt,coeff_coe,coeff_reflect,revAt_eq_self_of_lt h]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)

lemma coeff_initial {u v : PS} (h : PowerSeries.X^n ∣ u) :
    PowerSeries.coeff n (u*v) = PowerSeries.coeff n u * PowerSeries.constantCoeff v := by
  obtain ⟨t,rfl⟩ := h
  rw [mul_assoc,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow_mul']
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma quotient_series (hp : Top (n+4) p) (hq : Top n q) (hn : 0 < n) :
    PowerSeries.coeff 5 (reverseAt (n+4) p * (reverseAt n q)⁻¹) =
      (p-q*quotient n p q).coeff (n-1) := by
  let A := quotient n p q
  obtain ⟨ha,he⟩ := div_four hp hq hn
  have hz : PowerSeries.X^5 ∣ reverseAt (n+4) (p-q*A) :=
    reverse_dvd (by unfold A;omega)
  have hne : PowerSeries.constantCoeff (reverseAt n q) ≠ 0 := by
    rw [reverse_top hq];exact one_ne_zero
  have eq : reverseAt (n+4) p * (reverseAt n q)⁻¹ =
      reverseAt (n+4) (p-q*A) * (reverseAt n q)⁻¹ + reverseAt 4 A := by
    rw [reverse_sub,reverse_mul hq.cap ha.cap,sub_mul,mul_comm (reverseAt n q),
      mul_assoc,PowerSeries.mul_inv_cancel _ hne,mul_one,sub_add_cancel]
  rw [eq,map_add,reverse_after ha.cap (by decide : 4 < 5),add_zero,
    coeff_initial hz,PowerSeries.constantCoeff_inv,reverse_top hq,inv_one,mul_one,
    reverse_coeff (by omega : 5 ≤ n+4),show n+4-5=n-1 by omega]

end
end MultiplicationBudget.MeanPair
