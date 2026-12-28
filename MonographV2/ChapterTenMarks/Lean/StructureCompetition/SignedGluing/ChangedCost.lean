module

public import StructureCompetition.SignedGluing.OutputNorm

/-!
# Putting back the output translation and scale

SIGNED-GLUING.md (7). The operator norm is taken on the exact
coefficient subspace. No uniform bound on the translation or the
nonzero scale is needed.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {a : ℝ} {p : ℝ[X]}

theorem change_marked (ha : a ≠ 0) (t : ℝ) (hp : MarkedOutput p) :
    MarkedOutput (changeOutput a t p) := by
  obtain ⟨P,F,G,z,b,u,hs,hm,hz,hb,rfl⟩ := hp
  refine ⟨P,F,G,C a*z,a*b,t+u,hs,hm,mul_C_mem _ hz,mul_ne_zero ha hb,?_⟩
  rw [changeOutput,← taylor_taylor,map_mul C a b]
  simp only [map_add,taylor_mul,taylor_C]
  ring

theorem marked_change (ha : a ≠ 0) (t : ℝ) (hp : p.natDegree ≤ 44) :
    markedCost (coefficients (changeOutput a t p)) ≤ ‖outputLinear a t‖ * markedCost (coefficients p) := by
  have h := output_norm_pos ha t
  rw [mul_comm,← div_le_iff₀ h,markedCost,markedCost,Metric.infDist_closure,
    Metric.infDist_closure]
  apply (Metric.le_infDist marked_nonempty).mpr
  rintro _ ⟨q,hq,rfl⟩
  rw [div_le_iff₀ h,mul_comm]
  have he : coefficients (changeOutput a t q) ∈ markedImage := ⟨_,change_marked ha t hq,rfl⟩
  exact (Metric.infDist_le_dist_of_mem he).trans (output_bound a t hp hq.actual.1.le)

def Witness.penalty (d : Witness) (a t : ℝ) :=
  ‖outputLinear a t‖ * weight d.code * d.loss

theorem Witness.penalty_bound (d : Witness) (ha : a ≠ 0) (t : ℝ) :
    markedCost (coefficients (changeOutput a t d.output)) ≤ d.penalty a t := by
  apply (marked_change ha t d.output_degree.le).trans
  rw [penalty,mul_assoc]
  exact mul_le_mul_of_nonneg_left d.value_bound (output_norm_pos ha t).le

end
end StructureCompetition.SignedGluing
