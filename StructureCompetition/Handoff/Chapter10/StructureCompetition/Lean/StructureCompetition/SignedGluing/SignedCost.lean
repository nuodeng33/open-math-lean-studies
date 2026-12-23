module

public import StructureCompetition.SignedGluing.FrameMap

/-!
# Individual five-product tests on the full coefficient space

SIGNED-GLUING.md (1)–(2). Take the sign on the approximating
octic. The two full readouts come from one real program. The old
readout over a fixed prefix is arbitrary.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def signedImage (σ : Bool) : Set TrialSpace :=
  {x | ∃ f g, FiveReadout f g ∧ 0 ≤ orient σ (testResidue g) ∧ x = packed f g}

def rhoFive (σ : Bool) (x : TrialSpace) := Metric.infDist x (signedImage σ)

def overPrefix (P : Prefix) (x : TrialSpace) :=
  ∃ f g, MarkValue P f ∧ g-P.H ∈ early ∧ x = packed f g

def trivialPoint (P : Prefix) := packed (P.T^2) P.H

def originPrefix : Prefix := ⟨0,0,1,1,0,1/2,0,0⟩

theorem trivial_over (P : Prefix) : overPrefix P (trivialPoint P) := by
  have h : monicTwelve P.T := ⟨monic_T _,degree_T _⟩
  exact ⟨_,_,⟨_,T_mem P,_,T_mem P,h,h,by rw [pow_two,sub_self];exact P.V.zero_mem⟩,
    by rw [sub_self];exact early.zero_mem,rfl⟩

theorem overPrefix.signed {P : Prefix} {x : TrialSpace} {σ : Bool}
    (h : overPrefix P x) (ha : 0 ≤ orient σ (residue P)) : x ∈ signedImage σ := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  exact ⟨f,g,mark_readout hf hg,by rwa [test_residue hg],rfl⟩

theorem signed_nonempty (σ : Bool) : (signedImage σ).Nonempty := by
  refine ⟨_,(trivial_over originPrefix).signed ?_⟩
  rw [residue_rows]
  cases σ <;> norm_num [originPrefix,orient]

theorem rhoFive_nonneg (σ : Bool) (x : TrialSpace) : 0 ≤ rhoFive σ x :=
  Metric.infDist_nonneg

theorem rhoFive_lt {σ : Bool} {x : TrialSpace} {e : ℝ} :
    rhoFive σ x < e ↔
      ∃ f g, FiveReadout f g ∧ 0 ≤ orient σ (testResidue g) ∧ dist x (packed f g) < e := by
  rw [rhoFive,Metric.infDist_lt_iff (signed_nonempty σ)]
  constructor
  · rintro ⟨_,⟨f,g,hf,hg,rfl⟩,he⟩
    exact ⟨f,g,hf,hg,he⟩
  rintro ⟨f,g,hf,hg,he⟩
  exact ⟨_,⟨f,g,hf,hg,rfl⟩,he⟩

end
end StructureCompetition.SignedGluing
