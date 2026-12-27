module

public import StructureCompetition.Marks45.Chart

/-!
# Real factorization at all reciprocal positions including zero

NIL-SECANT-44.md (4), NIL-PHYSICAL-44.md §1. Working with M = C/2
keeps the denominator 1 + √D in the two input weights. The argument
also gives a genuine product at an arm discriminant equal to zero.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def armScale (v x : ℝ) := 1+√(1-4*v*x)
def armLeft (v x : ℝ) (n m : ℝ[X]) := C (armScale v x / 2)*n+C v*m
def armRight (v x : ℝ) (n m : ℝ[X]) := m+C (2*x/armScale v x)*n

theorem armScale_le (v x : ℝ) : 1 ≤ armScale v x :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem arm_coeff {v x : ℝ} (h : 0 ≤ 1-4*v*x) :
    armScale v x / 2 * (2*x/armScale v x) = x ∧
    armScale v x / 2 + v*(2*x/armScale v x) = 1 := by
  have hp := zero_lt_one.trans_le (armScale_le v x)
  constructor
  · field_simp
  field_simp
  unfold armScale
  linarith only [Real.sq_sqrt h]

theorem arm_split {v x : ℝ} (h : 0 ≤ 1-4*v*x) (n m : ℝ[X]) :
    armLeft v x n m * armRight v x n m = value x v n m := by
  obtain ⟨h₁,h₂⟩ := arm_coeff h
  calc
    _ = C (armScale v x / 2 * (2*x/armScale v x))*n^2 +
        C (armScale v x / 2 + v*(2*x/armScale v x))*n*m + C v*m^2 := by
      simp only [armLeft,armRight,map_mul,map_add]
      ring
    _ = _ := by rw [h₁,h₂,map_one,one_mul,value]

theorem one_mark {R : Reg} {x v : ℝ} {n m w : ℝ[X]} (h : 0 ≤ 1-4*v*x)
    (hn : n ∈ R) (hm : m ∈ R) (hw : w ∈ R) : oneProduct R (value x v n m+w) := by
  have hl : armLeft v x n m ∈ R := R.add_mem (mul_C_mem _ hn) (mul_C_mem _ hm)
  have hr : armRight v x n m ∈ R := R.add_mem hm (mul_C_mem _ hn)
  exact ⟨_,hl,_,hr,by rw [arm_split h,add_sub_cancel_left];exact hw⟩

end
end StructureCompetition.Marks45
