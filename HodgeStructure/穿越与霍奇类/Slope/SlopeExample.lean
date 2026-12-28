import SlopeLaurent
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace Delayed
open HahnSeries (single)
variable {D m : ℕ}

theorem positive (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ']
    have he := Finset.single_le_sum (s := antidiagonal n)
      (f := fun p : ℕ × ℕ => catalan p.1*catalan p.2) (fun _ _ => Nat.zero_le _)
      (show (n,0) ∈ antidiagonal n from mem_antidiagonal.mpr (Nat.add_zero n))
    exact lt_of_lt_of_le (by simpa using ih) he

theorem combine {I : Type*} (s : Finset I) (f : I → K) (e : ℤ) :
    single e (∑ i ∈ s, f i) = ∑ i ∈ s, single e (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,HahnSeries.single_add,ih]

def U (K : Type*) [Field K] (D : ℕ) := single (D:ℤ) (1:K)

def series (K : Type*) [Field K] (D : ℕ) : PowerSeries (HahnSeries ℤ K) :=
  PowerSeries.mk fun n => single (-((2*(n:ℤ)+1)*D)) (catalan n : K)

theorem recursion (K : Type*) [Field K] (D : ℕ) :
    C (U K D) * series K D = 1 + X * (series K D)^2 := by
  ext n : 1
  rw [coeff_C_mul,map_add,coeff_one]
  cases n with
  | zero =>
    simp [series,U,HahnSeries.single_mul_single]
  | succ n =>
    have h := coeff_X_pow_mul ((series K D)^2) 1 n
    rw [pow_one] at h
    rw [h,pow_two,coeff_mul]
    simp only [series,U, coeff_mk,HahnSeries.single_mul_single,one_mul,
      Nat.succ_ne_zero,ite_false,zero_add]
    rw [catalan_succ',Nat.cast_sum,combine]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨i,j⟩ := p
    have he : i+j=n := mem_antidiagonal.mp hp
    simp only [Nat.cast_mul,← he]
    have ha : (D : ℤ) + -((2*((i+j+1 : ℕ):ℤ)+1)*D) =
        -((2*(i:ℤ)+1)*D) + -((2*(j:ℤ)+1)*D) := by push_cast; ring
    rw [ha]

def branch (K : Type*) [Field K] (D : ℕ) : PowerSeries (HahnSeries ℤ K) :=
  C (U K D)-X*series K D

theorem quadratic (K : Type*) [Field K] (D : ℕ) :
    (branch K D)^2 = C (U K D) * branch K D - X := by
  unfold branch
  have hu := congrArg (fun b : PowerSeries (HahnSeries ℤ K) => X*b) (recursion K D)
  calc
    _ = C (U K D) * (C (U K D)-X*series K D) - X -
        X*(C (U K D)*series K D) + X*(1+X*(series K D)^2) := by ring
    _ = _ := by rw [hu,sub_add_cancel]

def delayed (K : Type*) [Field K] (D : ℕ) (m : ℕ) (hm : 0 < m) :=
  expand m hm.ne' (branch K D)

theorem delayed_eq (K : Type*) [Field K] (D : ℕ) (hm : 0 < m) :
    (delayed K D m hm)^2 = C (U K D) * delayed K D m hm - X^m := by
  rw [delayed,← map_pow,quadratic,map_sub,map_mul,expand_C,expand_X]

theorem coefficient (K : Type*) [Field K] (D : ℕ) (hm : 0 < m) (i : ℕ) :
    coeff (m*(i+1)) (delayed K D m hm) =
      single (-((2*(i:ℤ)+1)*D)) (-(catalan i : K)) := by
  have he := coeff_X_pow_mul (series K D) 1 i
  rw [pow_one] at he
  rw [delayed,coeff_expand_mul,branch,map_sub,he,coeff_C,ite_eq_right (Nat.succ_ne_zero _),
    zero_sub,series,coeff_mk,HahnSeries.single_neg]

end Delayed

end PoleSequence
end
