module

public import StructureCompetition.SignedGluing.UniformWindow

/-!
# Identifying a tested point and an active approximant

SIGNED-GLUING.md §2. An arbitrary signed approximation supplies
finite coordinates and an actual square at its recovered prefix.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def TestPoint (P : Prefix) (x : TrialSpace) :=
  P.h ≠ 0 ∧ ∃ f g, WeakPoint P f g ∧ x = packed f g

def domain (x : TrialSpace) := ∃ P, TestPoint P x

variable {P : Prefix} {x : TrialSpace} {v : Coords} {σ : Bool}

theorem TestPoint.regular (h : TestPoint P x) : window x := by
  obtain ⟨hh,_,_,hf,rfl⟩ := h
  exact hf.in_window hh

theorem TestPoint.recover (h : TestPoint P x) : base x = P := by
  obtain ⟨hh,_,_,hf,rfl⟩ := h
  exact hf.base_eq hh

theorem TestPoint.fixed (h : TestPoint P x) : normalized x = x := by
  obtain ⟨_,_,_,hf,rfl⟩ := h
  rw [normalized,hf.trial_top,trialLow,hf.unpack.1,hf.unpack.2,hf.normal.2]

theorem TestPoint.octic (h : TestPoint P x) : trialLow x-P.H ∈ early := by
  obtain ⟨_,_,_,hf,rfl⟩ := h
  rw [trialLow,hf.unpack.1,hf.unpack.2,hf.normal.2]
  exact hf.old

theorem active_exists (h : window x) (hs : x ∈ signedImage σ) :
    0 ≤ orient σ (residue (base x)) ∧
      ∃ v q, Active x v ∧ readSquare (base x) v = sqRows (base x) q := by
  obtain ⟨f,g,hf,hg,rfl⟩ := hs
  have h₁ := upper_packed (hf.1.trans_le (by decide : 24 ≤ 64)) g
  have h₂ := lower_packed (hf.2.1.trans_le (by decide : 8 ≤ 64)) f
  rw [window,h₁,h₂] at h
  obtain ⟨hh,hm,ho,he⟩ := hf.recovered h
  obtain ⟨v,hv⟩ := (mark_weak hm ho).assemble
  have ht := assembly_quotient (trialPrefix f g) v
  rw [← hv] at ht
  obtain ⟨q,hq⟩ := (product_iff_square ht hh).mp hm
  refine ⟨?_,v,q,?_,?_⟩
  · rwa [base,h₁,h₂,he]
  · rwa [Active,base,trialTop,h₁,h₂]
  rw [base,h₁,h₂]
  exact hq

end
end StructureCompetition.SignedGluing
