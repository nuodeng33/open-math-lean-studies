module

public import LogRank.PeriodIncrement
public import LogRank.SpreadWords

/-! Binary coordinate characters and their restrictions to arbitrary subgroups. -/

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

def restrict (χ : I → G → ℝ) (H : AddSubgroup G) (i : I) (x : H) := χ i x.val

omit [Fintype G] in
theorem Signs.restrict (h : Signs χ) (H : AddSubgroup G) : Signs (Periods.restrict χ H) := by
  refine ⟨fun i x => h.sq i x.val,fun i x y => h.add i x.val y.val,?_⟩
  intro x y
  by_cases he : x=y <;> simpa [Periods.restrict,he] using h.sum x.val y.val

def phi (z x : Spread.Word A) := ∏ i, Spread.sgn (z i * x i)

theorem binary_signs (A : Type) [Fintype A] :
    Signs (phi (A := A)) := by
  constructor
  · intro i x
    simp only [phi,← prod_mul_distrib,Spread.sgn_sq,prod_const_one]
  · intro i x y
    simp only [phi,Pi.add_apply,mul_add,Spread.sgn_add,prod_mul_distrib]
  intro x y
  have he (u v : ZMod 2) :
      (∑ a : ZMod 2, Spread.sgn (a*u) * Spread.sgn (a*v)) =
        if u=v then (2:ℝ) else 0 := by
    have hh : (univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [hh,sum_insert (by simp),sum_singleton,zero_mul,zero_mul,one_mul,one_mul,Spread.sgn_sq]
    by_cases h : u=v
    · subst v; rw [Spread.sgn_sq];norm_num
    rw [Spread.sgn_ne h,ite_eq_right h];ring
  have hh := Fintype.prod_sum (fun i (a : ZMod 2) => Spread.sgn (a*x i) * Spread.sgn (a*y i))
  unfold phi
  simp_rw [← prod_mul_distrib]
  rw [← hh]
  simp only [he]
  by_cases h : x=y
  · subst y; simp [Spread.Word,ZMod.card]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end LogRank.Periods
