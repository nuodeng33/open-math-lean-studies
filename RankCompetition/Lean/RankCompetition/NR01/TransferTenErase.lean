module

public import RankCompetition.NR01.TransferTenStitch

/-! Deleting a degree-two vertex which does not separate the
whole graph also preserves connectivity inside every
label star. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

lemma Together.erase (h : Together A) (hs : Simple A) (hc : Cycles A) (hx : Tip A X) :
    Together (A.erase X) := by
  intro U
  rw [hits_erase]
  by_cases hu : U ⊆ X
  · apply connected_erase (h U)
    intro g hg Y hy Z hz
    by_cases he : Y = Z
    · exact congrArg g he
    obtain ⟨T,ht⟩ := hx.focus hs
    obtain ⟨hy',hXY⟩ := mem_near.mp hy
    obtain ⟨hz',hXZ⟩ := mem_near.mp hz
    obtain ⟨hY,uy⟩ := mem_hits.mp (mem_erase.mp hy').2
    obtain ⟨hZ,uz⟩ := mem_hits.mp (mem_erase.mp hz').2
    have ht' : U ⊆ T := by
      rw [← ht.2 Y (mem_near.mpr ⟨hY,hXY⟩) Z (mem_near.mpr ⟨hZ,hXZ⟩) he]
      exact subset_inter (subset_inter hu uy) uz
    let e : EdgeLabels := fun _ _ => 0
    have hsk : Skew e := by intro i j;simp [e]
    have hprim (B : NineSets) : ExactOn B e := ⟨fun _ => 0,fun _ _ _ _ _ => by simp [e]⟩
    have hpg : Primitive (hits (A.erase X) T) e g := by
      have hsub : hits (A.erase X) T ⊆ (hits A U).erase X := by
        rw [← hits_erase]
        intro V hV
        exact mem_hits.mpr ⟨(mem_hits.mp hV).1,ht'.trans (mem_hits.mp hV).2⟩
      intro V hv W hw hvw
      exact (sub_eq_zero.mpr (hg V (hsub hv) W (hsub hw) hvw)).symm
    obtain ⟨f,hf⟩ := hc.patch hs hx.1 ht hsk (fun _ _ => hprim _) hpg
    have hf' : Flat (A.erase X) f := by
      intro V hv W hw hvw
      have eq := hf V (mem_erase.mp hv).2 W (mem_erase.mp hw).2 hvw
      rw [stitched_away (mem_erase.mp hv).1 (mem_erase.mp hw).1] at eq
      exact sub_eq_zero.mp eq.symm
    have eq := hx.2.2 f hf' Y (mem_erase.mpr ⟨(mem_erase.mp hy').1,hY⟩)
      Z (mem_erase.mpr ⟨(mem_erase.mp hz').1,hZ⟩)
    have eY := hf X hx.1 Y hY hXY
    have eZ := hf X hx.1 Z hZ hXZ
    rw [stitched_at (mem_erase.mp hy').1] at eY
    rw [stitched_at (mem_erase.mp hz').1] at eZ
    omega
  rw [erase_eq_of_notMem (by simp [hu])]
  exact h U

end RankCompetition.NR01.Odd.Ten.Peel
