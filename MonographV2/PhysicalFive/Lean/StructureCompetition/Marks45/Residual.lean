module

public import StructureCompetition.Marks45.Third

/-!
# The three unreduced rows of the fourth-product residual

QUARTIC-DIRECTIONS-44.md §1. We isolate tU, tU², U³ without
assuming that they form a basis. Terms with U⁴ and U⁵ are retained.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def rows (t U : ℝ[X]) (x y z : ℝ) :=
  C x*(t*U)+C y*(t*U^2)+C z*U^3

theorem raw_residual (t U : ℝ[X]) (w : Eleven) :
    T t U w-H t U w*J t U w =
      rows t U (w 2) (w 5-w 0*shiftU w) (w 7) -
      C (w 3*shiftSq w)*(t*U^4) - C (w 6*shiftU w)*U^4 - C (w 6*shiftSq w)*U^5 := by
  simp only [T,H,J,rows,shiftU,shiftSq,map_mul,map_add,map_sub,map_ofNat]
  ring

variable {t U : ℝ[X]} {A B D μ : ℝ}

theorem Table.times_quartic (h : Table t U A B D μ) (w : Eleven) :
    t*U^4 = rows t U (B-μ*w 0) (A-μ*w 3) (-μ*w 6)+C D*t+C μ*H t U w := by
  rw [h.rule]
  simp only [rows,H,map_mul,map_sub,map_neg]
  ring

def residualX (w : Eleven) (B μ : ℝ) :=
  w 2-w 3*shiftSq w*(B-μ*w 0)-w 6*shiftSq w*μ

def residualY (w : Eleven) (A μ : ℝ) :=
  w 5-w 0*shiftU w-w 3*shiftSq w*(A-μ*w 3)

def residualZ (w : Eleven) (A μ : ℝ) :=
  w 7+w 3*shiftSq w*μ*w 6-w 6*shiftSq w*A

theorem Table.residual (h : Table t U A B D μ) (w : Eleven) :
    T t U w-H t U w*J t U w -
      rows t U (residualX w B μ) (residualY w A μ) (residualZ w A μ)
      ∈ third t U w := by
  have he : T t U w-H t U w*J t U w -
      rows t U (residualX w B μ) (residualY w A μ) (residualZ w A μ) =
      -(C (w 3*shiftSq w)*(C D*t+C μ*H t U w) + C (w 6*shiftU w)*U^4 +
        C (w 6*shiftSq w)*(C B*U^2+C D*U)) := by
    rw [raw_residual,h.times_quartic w,h.fifth]
    simp only [rows,residualX,residualY,residualZ,map_mul,map_add,map_sub,map_neg]
    ring
  rw [he]
  let R := third t U w
  exact R.neg_mem (R.add_mem (R.add_mem
    (mul_C_mem _ (R.add_mem (old_mem (mul_C_mem _ h.quartic)) (mul_C_mem _ (new_mem _ _))))
    (old_mem (mul_C_mem _ h.power))) (old_mem (mul_C_mem _ (early.add_mem
      (mul_C_mem _ h.square) (mul_C_mem _ h.linear)))))

end
end StructureCompetition.Marks45
