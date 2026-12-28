module

public import StructureCompetition.Physical45.Scaled

/-! NIL-PHYSICAL-44. The arbitrary fixed quartic and all four free readouts. No exclusion of the monomial. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

structure Center where
  a : ℝ
  b : ℝ
  c : ℝ
  e₀ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  e₄ : ℝ

namespace Center

variable (y : Center)

def t := quartic y.a y.b y.c
def free : ℝ[X] := C y.e₀ + C y.e₁*X + C y.e₂*X^2 + C y.e₄*X^4
def origin : ℝ[X] := y.t^11 + y.free

theorem free_degree : y.free.natDegree ≤ 4 := by
  unfold free
  compute_degree!

theorem free_expand : y.free = (y.e₀-y.e₄*y.c) • row y.t 0 +
    (y.e₁-y.e₄*y.b) • row y.t 1 + (y.e₂-y.e₄*y.a) • row y.t 2 +
    y.e₄ • row y.t 4 := by
  norm_num [free,row,t,quartic,smul_eq_C_mul]
  ring

theorem origin_top : y.origin.natDegree = 44 ∧ y.origin.Monic := by
  have ht : (y.t^11).Monic := (quartic_top y.a y.b y.c).1.pow 11
  have hd : (y.t^11).natDegree = 44 := by rw [t,natDegree_pow,(quartic_top ..).2]
  have h := y.free_degree
  have eq := natDegree_add_eq_left_of_natDegree_lt
    (show y.free.natDegree < (y.t^11).natDegree by omega)
  refine ⟨eq.trans hd,?_⟩
  rw [Monic.def,←coeff_natDegree,origin,eq,coeff_add,ht.coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt (show y.free.natDegree < (y.t^11).natDegree by omega),add_zero]

theorem origin_high : y.origin.coeff 44 = 1 ∧ y.origin.coeff 43 = 0 := by
  have top := y.origin_top.2.coeff_natDegree
  rw [y.origin_top.1] at top
  refine ⟨top,?_⟩
  have eq := (quartic_top y.a y.b y.c).1.nextCoeff_pow 11
  have he : (quartic y.a y.b y.c).nextCoeff = 0 := by
    rw [nextCoeff,(quartic_top ..).2]
    norm_num [quartic,coeff_X_pow]
  rw [he,smul_zero,nextCoeff,natDegree_pow,(quartic_top ..).2] at eq
  rw [origin,coeff_add,coeff_eq_zero_of_natDegree_lt (show y.free.natDegree < 43 by
    have := y.free_degree;omega),add_zero]
  exact eq

theorem active_origin (τ : ℝ) : active y.a y.b y.c τ y.origin = 0 := by
  funext i
  have h := slot_bounds i
  have ht : y.t^11 = row y.t 44 := by norm_num [row]
  rw [active,origin,ht,y.free_expand]
  simp only [t,map_add,map_smul,entry_row _ _ _ _ (show 44 < 45 by decide),
    entry_row _ _ _ _ (show 0 < 45 by decide),entry_row _ _ _ _ (show 1 < 45 by decide),
    entry_row _ _ _ _ (show 2 < 45 by decide),entry_row _ _ _ _ (show 4 < 45 by decide)]
  simp [show slot i ≠ 0 by omega,show slot i ≠ 1 by omega,show slot i ≠ 2 by omega,
    h.2.2,show slot i ≠ 44 by omega]

end Center

end
end StructureCompetition.Physical45
