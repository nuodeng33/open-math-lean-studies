module

public import StructureCompetition.PencilSelection.FactorChecks
public import StructureCompetition.PencilSelection.ScaledGuards

/-!
# Every target has an exact guarded weak decomposition

PAIR-OBSTRUCTION.md §6. The same weak data that give the two
analytic selection rules pass all four pair tests. Remove the
centering and the leading normalization on the target itself.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {d : ℝ}

theorem TailData.guards (h : TailData Y d) : PairGuards (chosenFirst Y d) (chosenSecond Y d) := by
  let z : InBox := ⟨_,Metric.ball_subset_closedBall h.box⟩
  exact (seed_recipe z.property).guards (tailScale_pos h.negative).ne' (seed_guards z)

theorem normalized_target (hy : Y.natDegree = 44) :
    ∃ (p : ℝ[X]) (a t : ℝ), centered44 p ∧ a ≠ 0 ∧ Y = taylor t (C a*p) := by
  have hn : Y ≠ 0 := by intro he;rw [he,natDegree_zero] at hy;omega
  have ha : Y.coeff 44 ≠ 0 := by
    rw [← hy,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  let q := monicAt 44 Y
  let c := -(q.coeff 43)/44
  obtain ⟨hm,hd⟩ := monicAt_row hy (by decide)
  have h₁ : q.coeff 44 = 1 := hd ▸ hm.coeff_natDegree
  have h₂ : (taylor c q).coeff 43 = 0 := by
    rw [translated_row (show q.natDegree ≤ 44 from hd.le)]
    rw [show 44-43+1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.zero_add,Nat.choose_self,show 1+43=44 from rfl,
      Nat.choose_succ_self_right 43,h₁]
    unfold c
    push_cast
    ring
  refine ⟨taylor c q,Y.coeff 44,-c,⟨(leadingCoeff_taylor ..).trans hm,
    (natDegree_taylor ..).trans hd,h₂⟩,ha,?_⟩
  rw [taylor_mul,taylor_C,taylor_taylor,neg_add_cancel,taylor_zero]
  unfold q monicAt
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

def TailData.raw (h : TailData Y d) (a t : ℝ) (ha : a ≠ 0) : RawPencil :=
  ⟨_,_,_,h.recipe.standard,h.recipe.square.1,h.recipe.square.2,h.guards,
    a,1,t,ha,one_ne_zero⟩

theorem TailData.raw_mark (h : TailData Y d) (a t : ℝ) (ha : a ≠ 0) :
    hasMark (h.raw a t ha) := ⟨h.residue.ne,h.recipe.marked⟩

theorem TailData.raw_value (h : TailData Y d) (a t : ℝ) (ha : a ≠ 0) :
    let Q := h.raw a t ha
    ∃ z ∈ Q.old, Q.f*Q.g+z = taylor t (C a*Y) := by
  refine ⟨taylor t (C a * chosenOld Y d),Submodule.mem_map_of_mem (mul_C_mem _ h.old),?_⟩
  refine ((h.raw a t ha).translated (C a * chosenOld Y d)).trans ?_
  change taylor t (C (a*1)*(chosenFirst Y d*chosenSecond Y d)+C a*chosenOld Y d) = _
  rw [mul_one,← mul_add,← h.value]

theorem exact_weak_target (hy : Y.natDegree = 44) :
    ∃ Q : RawPencil, hasMark Q ∧ ∃ z ∈ Q.old, Q.f*Q.g+z = Y := by
  obtain ⟨p,a,t,hp,ha,he⟩ := normalized_target hy
  obtain ⟨_,h⟩ := (one_direction_target hp).exists
  rw [he]
  exact ⟨_,h.raw_mark a t ha,h.raw_value a t ha⟩

end
end StructureCompetition.PencilSelection
