module

public import StructureCompetition.Marks45.Table

/-!
# Producing the physical octic at the third gate

QUARTIC-DIRECTIONS-44.md §1. The chosen weights set the cubic
coefficient to g exactly. Both error terms are readouts of the first
two products by the ordinary table, including the quartic term.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def beta (w : Eleven) := (w 3-1)/2
def alpha (w : Eleven) := w 6-w 0*beta w

theorem third_identity (t U : ℝ[X]) (w : Eleven) :
    H t U w - (t+C (alpha w)*U + C (beta w)*U^2) *
      (t+C (w 0-alpha w)*U+C (w 3-beta w)*U^2) =
      -(C (alpha w*(w 0-alpha w))*U^2 + C (beta w*(w 3-beta w))*U^4) := by
  have he : alpha w*(w 3-beta w)+beta w*(w 0-alpha w) = w 6 := by
    unfold alpha beta
    ring
  unfold H
  rw [← he]
  simp only [map_mul,map_add,map_sub]
  ring

variable {t U : ℝ[X]} {A B D μ : ℝ}

theorem Table.third_product (h : Table t U A B D μ) (w : Eleven) :
    oneProduct early (H t U w) := by
  refine ⟨_,h.shift (alpha w) (beta w),_,h.shift (w 0-alpha w) (w 3-beta w),?_⟩
  rw [third_identity]
  exact early.neg_mem (early.add_mem (mul_C_mem _ h.square) (mul_C_mem _ h.power))

theorem Table.third_program (h : Table t U A B D μ) (w : Eleven) :
    Program initial 3 (third t U w) :=
  program_extend program_early (h.third_product w)

end
end StructureCompetition.Marks45
