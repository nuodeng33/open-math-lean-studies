module

public import LogRank.PeriodRegular

/-! Finite Fourier averaging on a possibly redundant list of sign characters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

def coef (χ : I → G → ℝ) (i : I) (a : G → ℝ) := ∑ x, χ i x * a x

theorem energy_formula (h : Signs χ) (a : G → ℝ) :
    ∑ i, (coef χ i a)^2 = (Fintype.card I:ℝ) * ∑ x, (a x)^2 := by
  have he (i : I) : (coef χ i a)^2 = ∑ x, ∑ y, (χ i x * χ i y) * (a x * a y) := by
    simp only [coef,sq,Finset.sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp [← Finset.sum_mul,h.sum,ite_mul,sq]

omit [Fintype I] [AddCommGroup G] in
theorem coef_sub (χ : I → G → ℝ) (i : I) (a b : G → ℝ) :
    coef χ i (fun x => a x - b x) = coef χ i a - coef χ i b := by
  simp [coef,mul_sub,sum_sub_distrib]

theorem coef_shift (hG : Spread.Binary G) (h : Signs χ) (i : I) (u : G) (a : G → ℝ) :
    coef χ i (fun x => a (x+u)) = χ i u * coef χ i a := by
  rw [coef,← Equiv.sum_comp (Equiv.addRight u),coef,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  change χ i (x+u) * a (x+u+u) = _
  rw [add_assoc x,hG,add_zero,h.add,mul_comm (χ i x),mul_assoc]

theorem coef_smooth (hG : Spread.Binary G) (h : Signs χ) (i : I) (U : Finset G)
    (a : G → ℝ) :
    coef χ i (fun x => avg U (fun u => a (x+u))) = avg U (χ i) * coef χ i a := by
  have e : (∑ x, χ i x * avg U (fun u => a (x+u))) =
      avg U (fun u => coef χ i (fun x => a (x+u))) := by
    simp only [coef,avg_sum,avg_mul]
  rw [← show coef χ i (fun x => avg U (fun u => a (x+u))) =
      ∑ x, χ i x * avg U (fun u => a (x+u)) from rfl] at e
  rw [e]
  simp only [coef_shift hG h]
  rw [avg,avg,← Finset.sum_mul,div_mul_eq_mul_div]

end LogRank.Periods
