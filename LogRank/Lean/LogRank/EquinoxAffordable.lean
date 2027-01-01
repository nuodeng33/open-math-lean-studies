module

public import LogRank.WillowAffordable
public import LogRank.VolumeAccess
public import LogRank.TunedTrace

/-! Access to bounded factorization costs through the nuclear norms of actual restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


def Cap (f : X → Y → Bool) (L : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
    nuclear (Paths.signed (cut f S T)) ≤ areaRoot ↥S ↥T * L

theorem Cap.affordable (h : 0 < L) (hcap : Cap f L) :
    Willow.Affordable f (2*L) := by
  intro A B ha hb
  have hl := hcap A B ha hb
  let _ := ha.to_subtype
  let _ := hb.to_subtype
  obtain ⟨U,V,hu,hv,he⟩ := clip (Paths.signed (cut f A B)) h hl
  have back {Z : Type} {S : Finset Z} (W : Finset ↥S) :
      ∃ e : ↥(ambient W) → ↥W, ∀ i, (e i).val.val = i.val := by
    have hx (i : ↥(ambient W)) : ∃ v : ↥W, v.val.val = i.val := by
      obtain ⟨w,hw,hw'⟩ := mem_ambient.mp i.property
      exact ⟨⟨w,hw⟩,hw'⟩
    exact Classical.axiomOfChoice hx
  obtain ⟨l,hl'⟩ := back U
  obtain ⟨e,he'⟩ := back V
  refine ⟨ambient U,Sparse.ambient_subset _,ambient V,Sparse.ambient_subset _,by simpa using hu,by simpa using hv,?_⟩
  change Blend.Price (Paths.signed (cut (cut f A B) U V)) _ at he
  have ht := he.pull l e
  simp only [cut,hl',he'] at ht
  exact ht

theorem cap_of_minors [Fintype Y] (hm : Minors (Paths.signed f) L)
    (hl : 0 ≤ L) (hr : (commMatrix f).rank ≤ r) :
    Cap f (8*L*height (r+1)) := by
  intro S T _ _
  have h₀ : Minors (Paths.signed (cut f S T)) L :=
    hm.restrict (Function.Embedding.subtype (fun i : X => i ∈ S))
      (Function.Embedding.subtype (fun j : Y => j ∈ T))
  have hr' : (commMatrix (cut f S T)).rank ≤ r :=
    (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hr
  exact h₀.trace hl ((Paths.signed_rank _).trans (Nat.add_le_add_right hr' 1))

end LogRank.Equinox
