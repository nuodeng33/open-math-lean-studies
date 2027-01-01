import ObKernel
import Mathlib.Algebra.Order.Ring.Abs

namespace FullRows
open Finset
variable {a : ℕ} (P : Tab a)

theorem value_split (i : Dim a) (h c : ℤ) :
    column a h c i = column a h 1 i * c := by simp [column]

theorem mass_split (h c : ℤ) :
    mass (column a h c) = mass (column a h 1)*c := by
  rw [mass,mass,sum_mul]
  exact sum_congr rfl (fun i _ => value_split i.castSucc h c)

theorem front_split (i : Dim a) (h c : ℤ) :
    front P (column a h c) i = front P (column a h 1) i * c := by
  rw [front,front,sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_assoc]
  exact congrArg (fun y => P i j.succ * y) (value_split j.castSucc h c)

theorem price_split (h c : ℤ) :
    price (solution P h c) = price (solution P h 1) * |c| := by
  simp only [price,solution,abs_neg,add_mul,sum_mul]
  rw [mass_split h c,← mul_assoc,abs_mul (h * mass _) c]
  congr 2
  · exact sum_congr rfl (fun i _ => by rw [value_split i h c,abs_mul])
  · exact sum_congr rfl (fun i _ => by rw [front_split P i h c,abs_mul])

variable {h : ℤ} (hh : 0≤h)
include hh
theorem mass_pos (ha : 0<a) :
    1 ≤ mass (column a h 1) := by
  have hx := single_le_sum (s := univ)
    (f := fun i : Fin a => column a h 1 i.castSucc)
    (fun i _ => by simp [column,pow_nonneg hh]) (mem_univ ⟨0,ha⟩)
  simpa [mass,column] using hx

variable (hp : Square P h)
include hp

theorem price_base : price (solution P h 1) = rate a h := by
  have hx (i : Dim a) : 0 ≤ column a h 1 i := by simp [column,pow_nonneg hh]
  have hy (i : Dim a) : 0 ≤ front P (column a h 1) i :=
    sum_nonneg fun j _ => mul_nonneg (hp.nonneg i j.succ) (hx j.castSucc)
  have hm : 0 ≤ h*mass (column a h 1) :=
    mul_nonneg hh (sum_nonneg fun j _ => hx j.castSucc)
  simp only [price,solution,abs_neg,abs_of_nonneg hm,fun i => abs_of_nonneg (hx i),
    fun i => abs_of_nonneg (hy i),c_total,total_front P hp,rate]
  ring

end FullRows
