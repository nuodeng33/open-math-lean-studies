module

public import StructureCompetition.MomentComparison.Axes

/-! Small trace-to-atom maps, their exact induced norms and defects. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

namespace DefectExample

abbrev Map := Sym ℝ →ₗ[ℝ] Sym Plane

def tiny (t : ℝ) (p : Plane) : Map := tr.smulRight (t • atom p)

def family : Family ℝ Plane := {z | 0 < z.2 ∧ ∃ p, ‖p‖ = 1 ∧ z.1 = tiny z.2 p}

variable {p : Plane} {t : ℝ}

lemma tiny_apply (t : ℝ) (p : Plane) (Z : Sym ℝ) :
    tiny t p Z = tr Z • t • atom p := rfl

lemma tiny_unit (t : ℝ) (p : Plane) : tiny t p (atom 1) = t • atom p := by
  rw [tiny_apply,tr_atom,norm_one,one_pow,one_smul]

lemma tiny_norm (hp : ‖p‖ = 1) (ht : 0 < t) (Z : Sym ℝ) :
    nuclear (tiny t p Z) = |tr Z| * t := by
  rw [tiny_apply,nuclear_scale,nuclear_scale,nuclear_atom,hp,one_pow,mul_one,abs_of_pos ht]

lemma tiny_mass (hp : ‖p‖ = 1) (ht : 0 < t) : mass (tiny t p) = t := by
  apply le_antisymm
  · refine mass_le_iff.mpr ?_
    intro Z hZ
    rw [tiny_norm hp ht]
    have h : |tr Z| ≤ nuclear Z := by
      rw [← observe_id]
      exact observe_unit (by simp) _
    exact mul_le_of_le_one_left ht.le (h.trans hZ)
  have h := mass_le_on (tiny t p) (A := atom 1) (by simp)
  rw [tiny_norm hp ht,tr_atom,norm_one,one_pow,abs_one,one_mul] at h
  exact h

lemma tiny_defect (hp : ‖p‖ = 1) (ht : 0 < t) : Defect line axes (tiny t p) t := by
  refine ⟨ht.le,fun x _ => ?_⟩
  apply (axes.distance_le axes.moments_zero _).trans
  rw [zero_sub,← neg_one_smul ℝ,nuclear_scale,tiny_norm hp ht,tr_atom,
    abs_neg,abs_one,one_mul,abs_of_nonneg (sq_nonneg _),mul_comm]

lemma family_controlled : Controlled line axes family := by
  rintro Φ b ⟨hb,p,hp,hΦ⟩
  change Φ = tiny b p at hΦ
  rw [hΦ]
  exact tiny_defect hp hb

end DefectExample

end

end StructureCompetition.MomentComparison
