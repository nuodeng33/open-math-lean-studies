module

public import StructureCompetition.PrefixFamilies.Extension

/-! PREFIX-CONTACT §2. Polynomial coefficients of the two general input arms. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

structure Arm where
  t : ℝ
  a : ℝ
  b : ℝ
  r : ℝ
  c : ℝ
  d : ℝ

def Arm.poly (x : Arm) : ℝ[X] :=
  C x.t*X^6 + C x.a*X^5 + C x.b*X^4 + C x.r*X^3 + C x.c*X^2 + C x.d*X

def Arm.inSpace (x : Arm) (θ : Parameters) := x.r = θ.u*x.b + θ.v*x.a + θ.w*x.t

def Arm.gain (x : Arm) (θ : Parameters) := x.c - θ.u*x.r - θ.v*x.b - θ.w*x.a

def tailCost (θ : Parameters) (x y : Arm) :=
  θ.u*(x.c*y.c) + θ.v*(x.c*y.r+x.r*y.c) + θ.w*(x.c*y.b+x.r*y.r+x.b*y.c)

variable {θ : Parameters} {Y : ℝ[X]} {x y : Arm}

theorem Arm.mem (hx : x.inSpace θ) : x.poly ∈ space θ := by
  refine (mem_space θ).mpr ⟨?_,?_⟩
  · unfold poly
    compute_degree!
  unfold inSpace at hx
  norm_num [poly,missing,coeff_X_pow]
  rw [hx]
  ring

theorem scalar_row (θ : Parameters) (x y : Arm) :
    missing θ (x.poly*y.poly) =
      x.d*y.gain θ + y.d*x.gain θ - tailCost θ x y := by
  change (x.poly*y.poly).coeff 3 - θ.u*(x.poly*y.poly).coeff 4 -
    θ.v*(x.poly*y.poly).coeff 5 - θ.w*(x.poly*y.poly).coeff 6 = _
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,Arm.poly,coeff_X,coeff_X_pow,Arm.gain,tailCost]
  ring

theorem high_rows (x y : Arm) :
    (x.poly*y.poly).coeff 12 = x.t*y.t ∧
    (x.poly*y.poly).coeff 11 = x.t*y.a+x.a*y.t ∧
    (x.poly*y.poly).coeff 10 = x.t*y.b+x.a*y.a+x.b*y.t ∧
    (x.poly*y.poly).coeff 9 = x.t*y.r+x.a*y.b+x.b*y.a+x.r*y.t ∧
    (x.poly*y.poly).coeff 8 = x.t*y.c+x.a*y.r+x.b*y.b+x.r*y.a+x.c*y.t ∧
    (x.poly*y.poly).coeff 7 = x.t*y.d+x.a*y.c+x.b*y.r+x.r*y.b+x.c*y.a+x.d*y.t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [Finset.sum_range_succ,Arm.poly,coeff_X,coeff_X_pow] <;> ring

theorem solve_rows (hx : x.inSpace θ) (hy : y.inSpace θ) (deg : Y.natDegree ≤ 12)
    (h₁₂ : Y.coeff 12 = x.t*y.t)
    (h₁₁ : Y.coeff 11 = x.t*y.a+x.a*y.t)
    (h₁₀ : Y.coeff 10 = x.t*y.b+x.a*y.a+x.b*y.t)
    (h₉ : Y.coeff 9 = x.t*y.r+x.a*y.b+x.b*y.a+x.r*y.t)
    (h₈ : Y.coeff 8 = x.t*y.c+x.a*y.r+x.b*y.b+x.r*y.a+x.c*y.t)
    (h₇ : Y.coeff 7 = x.t*y.d+x.a*y.c+x.b*y.r+x.r*y.b+x.c*y.a+x.d*y.t)
    (hr : missing θ Y = x.d*y.gain θ + y.d*x.gain θ - tailCost θ x y) :
    runs θ 1 Y := by
  refine runs_one.mpr ⟨_,Arm.mem hx,_,Arm.mem hy,(mem_space θ).mpr ⟨?_,?_⟩⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases le : i ≤ 12
    · obtain ⟨r₁₂,r₁₁,r₁₀,r₉,r₈,r₇⟩ := high_rows x y
      interval_cases i <;> simp only [h₁₂,h₁₁,h₁₀,h₉,h₈,h₇,r₁₂,r₁₁,r₁₀,r₉,r₈,r₇]
    have h := natDegree_mul_le.trans (Nat.add_le_add
      (space_bound θ _ (Arm.mem hx)) (space_bound θ _ (Arm.mem hy)))
    rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega))]
  rw [map_sub,scalar_row,hr,sub_self]

end
end StructureCompetition.PrefixFamilies
