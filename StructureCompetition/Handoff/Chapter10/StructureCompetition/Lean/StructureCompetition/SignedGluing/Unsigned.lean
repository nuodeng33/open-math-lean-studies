module

public import StructureCompetition.SignedGluing.CommonCost

/-!
# The two signed infima recover the unrestricted test near the target

SIGNED-GLUING.md §1. The ordinary unsigned test allows lower output
degrees. Its minimum with the leading-coefficient threshold is unchanged
by the exact-degree condition.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def cappedFive : Set TrialSpace :=
  {x | ∃ f g : ℝ[X], f.natDegree ≤ 24 ∧ g.natDegree ≤ 8 ∧
    (∃ W, Program initial 5 W ∧ f ∈ W ∧ g ∈ W) ∧ x = packed f g}

def rhoUnsigned (x : TrialSpace) := Metric.infDist x cappedFive

def threshold (x : TrialSpace) := min |x.1 24| |x.2 8|

theorem signed_subset (σ : Bool) : signedImage σ ⊆ cappedFive := by
  rintro _ ⟨f,g,h,_,rfl⟩
  exact ⟨f,g,h.1.le,h.2.1.le,h.2.2,rfl⟩

theorem unsigned_le (x : TrialSpace) (σ : Bool) : rhoUnsigned x ≤ rhoFive σ x := by
  apply (Metric.le_infDist (signed_nonempty σ)).mpr
  exact fun _ hy => Metric.infDist_le_dist_of_mem (signed_subset σ hy)

theorem exact_near {x y : TrialSpace} (h : y ∈ cappedFive) (hd : dist x y < threshold x) :
    ∃ σ, y ∈ signedImage σ := by
  obtain ⟨f,g,hf,hg,hP,rfl⟩ := h
  have h₁ (u v : Ambient) (i : Fin 65) (hh : dist u v < |u i|) : v i ≠ 0 := by
    rw [dist_eq_norm] at hh
    intro hz
    have he := (PiLp.norm_apply_le (u-v) i).trans_lt hh
    simp [hz] at he
  rw [packed,Prod.dist_eq,threshold] at hd
  have hf' : f.coeff 24 ≠ 0 :=
    h₁ _ _ 24 (lt_of_le_of_lt (le_max_left _ _) (lt_min_iff.mp hd).1)
  have hg' : g.coeff 8 ≠ 0 :=
    h₁ _ _ 8 (lt_of_le_of_lt (le_max_right _ _) (lt_min_iff.mp hd).2)
  have hm : FiveReadout f g := ⟨natDegree_eq_of_le_of_coeff_ne_zero hf hf',
    natDegree_eq_of_le_of_coeff_ne_zero hg hg',hP⟩
  rcases le_total 0 (testResidue g) with he|he
  · exact ⟨true,f,g,hm,he,rfl⟩
  exact ⟨false,f,g,hm,neg_nonneg.mpr he,rfl⟩

theorem unsigned_min {x : TrialSpace} (h : rhoUnsigned x < threshold x) :
    rhoUnsigned x = min (rhoFive true x) (rhoFive false x) := by
  refine le_antisymm (le_min (unsigned_le _ _) (unsigned_le _ _)) ?_
  by_contra! he
  have hn := (signed_nonempty true).mono (signed_subset true)
  obtain ⟨y,hy,hl⟩ := (Metric.infDist_lt_iff hn).mp (lt_min h he)
  obtain ⟨σ,hσ⟩ := exact_near hy (lt_min_iff.mp hl).1
  have hh : min (rhoFive true x) (rhoFive false x) ≤ rhoFive σ x := by
    cases σ
    · exact min_le_right _ _
    exact min_le_left _ _
  exact (hh.trans (Metric.infDist_le_dist_of_mem hσ)).not_gt (lt_min_iff.mp hl).2

end
end StructureCompetition.SignedGluing
