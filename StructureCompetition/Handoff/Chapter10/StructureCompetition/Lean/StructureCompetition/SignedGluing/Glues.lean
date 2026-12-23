module

public import StructureCompetition.SignedGluing.SmallRule

/-!
# Using one common prefix for a whole finite family

SIGNED-GLUING.md (2)–(3). The weak inequality in the sign test is
retained. The argument includes zero cost without assuming attainment.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {S : Set TrialSpace} {K δ e : ℝ} {P : Prefix} {x : ι → TrialSpace}

theorem SmallRule.glue (h : SmallRule S K δ) (hS : ∀ i, x i ∈ S)
    (hp : ∀ i, TestPoint P (x i)) (he : epsilon x < e) (ht : e < δ) :
    ∃ σ, |shift P σ e| ≤ K*e ∧ (chosen P σ e).h ≠ 0 ∧
      ∃ y, (∀ i, overPrefix (chosen P σ e) (y i)) ∧
        dist x y ≤ K * rate (residue P) e := by
  obtain ⟨σ,hσ⟩ := winning_sign x
  have hu (i : ι) := h.use _ (hS i) P (hp i) σ e ((hσ i).trans_lt he) ht
  choose y hy hd using fun i => (hu i).2.2
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨σ,(hu i).1,(hu i).2.1,y,hy,(dist_pi_le_iff (dist_nonneg.trans (hd i))).mpr hd⟩

theorem SmallRule.common (h : SmallRule S K δ) (hS : ∀ i, x i ∈ S)
    (hp : ∀ i, TestPoint P (x i)) (he : epsilon x < δ)
    {R : Prefix → Prop} (hR : ∀ Q : Prefix, Q.h ≠ 0 → R Q) :
    commonCost R x ≤ K * rate (residue P) (epsilon x) := by
  apply ge_of_tendsto ((rate_tendsto (residue P) (epsilon_nonneg x)).const_mul K)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with e hl hr
  obtain ⟨σ,_,hh,y,hy,hd⟩ := h.glue hS hp hl hr
  exact (Metric.infDist_le_dist_of_mem
    (show y ∈ commonImage R ι from ⟨_,hR _ hh,hy⟩)).trans hd

end
end StructureCompetition.SignedGluing
