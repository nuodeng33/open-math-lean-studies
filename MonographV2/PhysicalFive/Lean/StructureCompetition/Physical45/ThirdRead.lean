module

public import StructureCompetition.Physical45.Starting

/-! Two linear operands for the octic and the compensating readout. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}

lemma Early.shift (h : Early b S) (ht : Wire b S (fun _ => t))
    (hu : Continuous τ) {a c : D → ℝ} (ha : Continuous a) (hc : Continuous c) :
    Wire b S (fun x => t+C (a x)*(C (τ x)*X)+C (c x)*(C (τ x)*X)^2) :=
  (ht.add ((h.input.scale hu).scale ha)).add ((h.power hu).scale hc)

theorem third_gate [CompactSpace D] (hs : Stage S) (h : Early b S)
    (ht : Wire b S (fun _ => t)) (hu : Continuous τ) (hw : Continuous w) :
    ∃ R : D → Bank (n+1), Stage R ∧ Early b R ∧
      Wire b R (fun x => H t (C (τ x)*X) (w x)) := by
  have hw' (i : Fin 11) : Continuous (fun x => w x i) :=
    (continuous_apply i).comp hw
  have hc : Continuous (fun x => beta (w x)) := by
    unfold beta
    exact ((hw' 3).sub continuous_const).div_const _
  have ha : Continuous (fun x => alpha (w x)) := (hw' 6).sub ((hw' 0).mul hc)
  have hf := h.shift ht hu ha hc
  have hg := h.shift ht hu ((hw' 0).sub ha) ((hw' 3).sub hc)
  have h₁ := (h.power hu).scale (ha.mul ((hw' 0).sub ha))
  have h₂ := (h.power_four hu).scale (hc.mul ((hw' 3).sub hc))
  refine ⟨_,hs.push hf hg,h.old _,((fresh _ _ _).sub ((h₁.add h₂).old _)).congr ?_⟩
  intro x
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [sub_eq_add_neg,add_comm]
  exact (sub_eq_iff_eq_add.mp (third_identity t (C (τ x)*X) (w x))).symm

end
end StructureCompetition.Physical45.Weights
