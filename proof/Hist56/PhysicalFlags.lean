module
public import Hist56.FinalSieve
public import Hist56.WordExclusions
public import Hist56.FiniteFlags

@[expose] public section

-- OriginalEndpoint.lean
section

/-! The two published tables use identical entries. This connects
    the full finite calculation to the geometric exclusions. -/
namespace MF25.ChapterSix.OriginalEndpoint
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection
open StructureCompetition.IsolatedGaps StructureCompetition.RealProjection
open RealHistory UpperComplete
noncomputable section
set_option maxRecDepth 16384

theorem same_table : Table56.roster = table60 := rfl

theorem verified_table : Table56.sieve table60 8 [] = true :=
  same_table ▸ Table56.row0_0

theorem outside_thin : Thin (full56 \ wordUnion56 listed32) :=
  original_minus_32 verified_table

theorem complete_density : Dense full56 ↔ Dense (wordUnion56 listed32) :=
  original_density_iff_words verified_table

#print axioms same_table
#print axioms verified_table
#print axioms outside_thin
#print axioms complete_density

end
end MF25.ChapterSix.OriginalEndpoint
end

-- AllFlagFibers.lean
section
namespace MF25.ChapterSix.FlagFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete MF25.ChapterSix.ZeroSlack MF25.ChapterSix.Marked
noncomputable section
/-- Finite *bound* on actual words of this length. Never evaluated in the proof:
each successor is finite because both heads are earlier pivots and z≤a+b. -/
def candidateWords : ℕ → Finset GateWord
| 0 => {[]}
| n+1 => insert [] ((candidateWords n).biUnion fun l=>(gatePivots l).biUnion
    (fun a=>(gatePivots l).biUnion (fun b=>(Finset.range (a+b+1)).image
      (fun z=>(a,b,z)::l))))
theorem candidate_complete {l : GateWord} {V : Reg} (h : GateHistory l V) {n : ℕ} (hle : l.length≤n) :
    l∈candidateWords n := by
  induction h generalizing n with
  | start =>
    cases n with
    | zero => exact Finset.mem_singleton_self _
    | succ n => exact Finset.mem_insert_self ..
  | @push l V p q a b z h _ _ _ _ _ step _ ih =>
    cases n with
    | zero => simp at hle
    | succ n =>
      apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨l, ih (by simpa using hle),?_⟩
      exact Finset.mem_biUnion.mpr ⟨a,step.1,Finset.mem_biUnion.mpr
        ⟨b,step.2.1,Finset.mem_image.mpr ⟨z,Finset.mem_range.mpr
          (Nat.lt_succ_of_le step.2.2.2.2.2.1),rfl⟩⟩⟩
theorem all_word_flags_good {l : GateWord} (hl : l.length ≤ 8) : Good (fun x=>(flags l x).Finite) := by
  classical
  by_cases yes : l∈listed32
  · exact flag_finite yes
  obtain ⟨g,hg,ha,he⟩ := unlisted_word_thin hl yes OriginalEndpoint.verified_table
  refine ⟨g,hg,ha,?_⟩
  intro x hn
  have empty : flags l x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro L ⟨V,hc,trail,hp⟩
    exact hn (he x (subset_closure ⟨hc,V,history_iff_trail.mpr ⟨_,trail⟩,hp⟩))
  rw [empty]
  exact Set.finite_empty
private theorem assemble_finite (S : Finset GateWord)
    (covers : ∀ {l : GateWord} {V : Reg}, GateHistory l V → l.length≤8 → l∈S) :
    Good (fun x=>Set.Finite {L : List (GateWord×Reg) | ∃ l : GateWord, l.length ≤ 8 ∧ L∈flags l x}) := by
  classical
  let T := S.filter (fun l=>l.length≤8)
  have bound (l : T) : l.val.length≤8 := by
    have he:l.val∈S.filter (fun l=>l.length≤8) := l.property
    exact (Finset.mem_filter.mp he).2
  have H := Good.all (fun l:T=>all_word_flags_good (l:=l.val) (bound l))
  apply H.mono
  intro x hx
  have hu : (⋃ l:T, flags l.val x).Finite := Set.finite_iUnion hx
  apply hu.subset
  rintro L ⟨l,hl,hL⟩
  obtain ⟨V,hc,trail,hp⟩:=hL
  exact Set.mem_iUnion.mpr ⟨⟨l,Finset.mem_filter.mpr ⟨covers (history_iff_trail.mpr ⟨_,trail⟩) hl,hl⟩⟩,⟨V,hc,trail,hp⟩⟩
attribute [irreducible] candidateWords
private theorem cover_eight (n : ℕ) (hn : 8≤n) {l:GateWord} {V:Reg} (h:GateHistory l V) (len:l.length≤8) : l∈candidateWords n := @candidate_complete l V h n (le_trans len hn)
set_option maxRecDepth 8192
/-- All chronological flags taken together have finite fiber outside one proper
algebraic set, including unlisted words when they can realize the same target
as a listed one. This is about the space *sequence*, not the raw parameters. -/
theorem all_actual_eight_flags_finite :
    Good (fun x=>Set.Finite {L : List (GateWord×Reg) | ∃ l : GateWord, l.length ≤ 8 ∧ L∈flags l x}) := by
  exact @assemble_finite (candidateWords 8) (@cover_eight 8 (by decide))
#print axioms all_actual_eight_flags_finite
end
end MF25.ChapterSix.FlagFiber
end
