module

public import StructureCompetition.SignedGluing.SignedCost

/-!
# One sign versus one common prefix

SIGNED-GLUING.md (2)–(3). Maximize over the finite family only
after taking each signed individual infimum. For the common cost
allow arbitrary centered standard prefixes or just those with h nonzero.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def worstSigned (σ : Bool) (x : ι → TrialSpace) := ⨆ i, rhoFive σ (x i)

def epsilon (x : ι → TrialSpace) := min (worstSigned true x) (worstSigned false x)

def commonImage (R : Prefix → Prop) (ι : Type*) : Set (ι → TrialSpace) :=
  {y | ∃ P, R P ∧ ∀ i, overPrefix P (y i)}

def commonCost (R : Prefix → Prop) (x : ι → TrialSpace) :=
  Metric.infDist x (commonImage R ι)

omit [Fintype ι] in
theorem worst_le {σ : Bool} {x : ι → TrialSpace} {e : ℝ}
    (h : ∀ i, rhoFive σ (x i) ≤ e) : worstSigned σ x ≤ e := ciSup_le h

omit [Nonempty ι] in
theorem le_worst (σ : Bool) (x : ι → TrialSpace) (i : ι) :
    rhoFive σ (x i) ≤ worstSigned σ x :=
    le_ciSup (Set.finite_range (fun j => rhoFive σ (x j))).bddAbove i

theorem epsilon_nonneg (x : ι → TrialSpace) : 0 ≤ epsilon x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h (σ) := (rhoFive_nonneg σ (x i)).trans (le_worst σ x i)
  exact le_min (h true) (h false)

omit [Nonempty ι] in
theorem winning_sign (x : ι → TrialSpace) :
    ∃ σ, ∀ i, rhoFive σ (x i) ≤ epsilon x := by
  rcases le_total (worstSigned true x) (worstSigned false x) with h|h
  · exact ⟨true,fun i => (le_worst true x i).trans_eq (min_eq_left h).symm⟩
  exact ⟨false,fun i => (le_worst false x i).trans_eq (min_eq_right h).symm⟩

theorem common_nonempty {R : Prefix → Prop} (h : ∀ P : Prefix, P.h ≠ 0 → R P) (ι : Type*) :
    (commonImage R ι).Nonempty :=
  ⟨fun _ => trivialPoint originPrefix,originPrefix,h _ (by norm_num [originPrefix,Prefix.h]),
    fun _ => trivial_over _⟩

theorem epsilon_le_common {R : Prefix → Prop} (h : ∀ P : Prefix, P.h ≠ 0 → R P)
    (x : ι → TrialSpace) : epsilon x ≤ commonCost R x := by
  apply (Metric.le_infDist (common_nonempty h ι)).mpr
  rintro y ⟨P,_,hy⟩
  have hσ : ∃ σ, 0 ≤ orient σ (residue P) := by
    rcases le_total 0 (residue P) with h₁|h₁
    · exact ⟨true,h₁⟩
    exact ⟨false,neg_nonneg.mpr h₁⟩
  obtain ⟨σ,hσ⟩ := hσ
  have hle : epsilon x ≤ worstSigned σ x := by
    cases σ
    · exact min_le_right _ _
    exact min_le_left _ _
  exact hle.trans (worst_le fun i =>
    (Metric.infDist_le_dist_of_mem ((hy i).signed hσ)).trans (dist_le_pi_dist x y i))

end
end StructureCompetition.SignedGluing
