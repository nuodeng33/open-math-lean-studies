module

public import StructureCompetition.SignedGluing.OppositeLimit

/-!
# Incompatible signs at the exceptional prefix

FIVE-JOINT.md §4. Both unsigned infima vanish. For each individual
position the distance to the fixed product image is strictly positive.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem signed_fixed {x : TrialSpace} {P : Prefix} {σ : Bool}
    (h : TestPoint P x) (hs : 0 ≤ orient σ (residue P)) :
    rhoFive σ x ≤ gammaDist P x := by
  obtain ⟨_,f,g,hf,rfl⟩ := h
  apply (Metric.le_infDist (gamma_nonempty P)).mpr
  rintro _ ⟨p,hp,rfl⟩
  have ho : overPrefix P (packed p g) := ⟨p,g,hp,hf.old,rfl⟩
  have hu := Metric.infDist_le_dist_of_mem (x:=packed f g) (ho.signed hs)
  rw [packed,packed,Prod.dist_eq] at hu
  simpa only [packed,dist_self,max_eq_left dist_nonneg,rhoFive] using hu

theorem opposite_box : oppositeParams ∈ exampleBox := by
  norm_num [oppositeParams,exampleBox,Metric.mem_closedBall,dist_zero_right,Prod.norm_def]

theorem opposite_signed_pos : 0 < epsilon (trials oppositeParams) := by
  by_contra! h
  have hw := example_weak base_h 0 0 0 1
  exact opposite_joint.not_ge (signed_pair_zero hw.standard hw.first hw.second base_h
    (D:=(examplePrefix 0).H) (E:=(examplePrefix 0).H) (by simp) (by simp)
    (s:=-1) (t:=1) (by norm_num) (le_antisymm h (epsilon_nonneg _))).le

theorem opposite_free (i : Bool) :
    rhoFive (!i) (trials oppositeParams i) = 0 := by
  cases i
  · exact opposite_cost (t:=-1) (σ:=true) (Or.inl rfl) (by norm_num [orient])
  exact opposite_cost (t:=1) (σ:=false) (Or.inr rfl) (by norm_num [orient])

theorem opposite_failure (i : Bool) :
    rhoUnsigned (trials oppositeParams i) = 0 ∧
    0 < gammaDist (examplePrefix 0) (trials oppositeParams i) := by
  refine ⟨le_antisymm ((unsigned_le _ _).trans_eq (opposite_free i)) Metric.infDist_nonneg,?_⟩
  apply opposite_signed_pos.trans_le
  apply (epsilon_le _ i).trans
  apply worst_le
  intro j
  by_cases h : i = j
  · subst j
    exact signed_fixed (trials_weak opposite_box i) (σ:=i)
      (by rw [example_eta 0];cases i <;> simp [orient])
  have he : i = !j := by cases i <;> cases j <;> simp_all
  rw [he,opposite_free]
  exact Metric.infDist_nonneg

end
end StructureCompetition.SignedGluing
