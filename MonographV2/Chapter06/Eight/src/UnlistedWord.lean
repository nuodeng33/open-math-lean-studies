import OriginalDensity
namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory MF25.ChapterSix.RealHistory MF25.ChapterSix.MainBudget MF25.ChapterSix.Table56
open scoped Polynomial
noncomputable section
set_option maxRecDepth 16384
theorem exact_word_in_table {l:GateWord} {V : Reg} {p : ℝ[X]} (h:GateHistory l V)
    (hl:l.length≤8) (hp:p∈V) (hd:p.natDegree=56)
    (hi:AlgebraicIndependent ℚ (fun i:Fin 57=>p.coeff i.val))
    {S:Finset GateWord} (cert:sieve S 8 []=true) : l∈S := by
  have ⟨len,room⟩ := length_eight h hl hp hd hi
  obtain ⟨piv,weak⟩ := actual_end_test h.funded hp hd (by decide) hi
  have last : ∀ a b z l', l=(a,b,z)::l' → z≤56 := by
    rintro a b z l' rfl
    exact last_at_most h (by simp at len;omega) hp hd hi
  have check := reaches h (r:=0) cert (by omega) room (fun _=>piv) (fun _=>last)
  rw [sieve,decide_eq_true_eq] at check
  rcases check with ht|bad
  · exact ht
  exfalso;apply bad
  obtain ⟨fund,leg⟩ := exact_budget h
  refine ⟨piv,weak,gp_of_legal leg,?_,?_⟩
  · cases l with
    | nil=>simp at len
    | cons v l=>
      obtain ⟨a,b,z⟩:=v
      cases l with
      | nil=>simp at len
      | cons u l=>
        obtain ⟨a',b',z'⟩:=u
        change a<z'→b<z'→57≤cash l+8+_
        rw [cash_eq]
        exact fun ha hb=>GramTail.two_last h (by simp at len;omega) ha hb hp hd hi
  rw [cash_eq]
  exact (actual_end_test fund hp hd (by decide) hi).2
/-- Any *specified* non-surviving chronological word is nondominant,
even when all of its outputs also admit an unrelated surviving history. -/
theorem unlisted_word_thin {l:GateWord} (hl:l.length≤8) (hn:l∉listed32)
    (cert:sieve table60 8 []=true) : Thin {x|word56 l x} := by
  by_cases hr : l∈restored58
  · have hh := (Finset.mem_union.mp (exact_partition ▸ hr)).resolve_left hn
    obtain ⟨g,hg,ha,hz⟩:=original_exclusions_thin
    exact ⟨g,hg,ha,fun x hx=>hz _ (closure_mono (fun y hy=>show y∈wordUnion56 all26 from ⟨l,hh,hy⟩) hx)⟩
  apply thin_of_dependent ((make_rows 56).zero.neg.and (history_semialgebraic l make_rows make_short))
  rintro x ⟨eq,V,h,hp⟩ hi
  have hd : (make x).natDegree=56 := natDegree_eq_of_le_of_coeff_ne_zero (make_height x) eq
  have ho : AlgebraicIndependent ℚ (fun i:Fin 57=>(make x).coeff i.val) :=
    (show (fun i : Fin 57 => (make x).coeff i.val)=x from funext (make_get x)).symm ▸ hi
  have hm := exact_word_in_table h hl hp hd ho cert
  rcases Finset.mem_insert.mp hm with rfl|hh
  · exact Special20.special_terminal h hp ho
  rcases Finset.mem_insert.mp hh with rfl|hrem
  · exact GramTail.erase_three_squares h hp ho
  exact hr hrem
#print axioms unlisted_word_thin
end
end MF25.ChapterSix.UpperComplete
