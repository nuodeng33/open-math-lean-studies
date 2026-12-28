module
public import Hist56.ThreeSquares
public import Hist56.Restored

@[expose] public section

-- UpperComplete.lean
section
namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
set_option maxRecDepth 16384
def table60 := insert Special20.word8 (insert GramTail.threeSquares restored58)
def full56 : Set (VectorAt 56) :=
  {x | (make x).coeff 56 ≠ 0 ∧ Output initial 8 (make x)}

theorem original_to_restored {V : Reg} {p : ℝ[X]} (hist : Program initial 8 V)
    (hp : p∈V) (hd : p.natDegree=56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val))
    (cert : Table56.sieve table60 8 [] = true) : ∃ l∈restored58, GateHistory l V := by
  obtain ⟨l,hl,h⟩ := Table56.complete hist hp hd hi cert
  rcases Finset.mem_insert.mp hl with rfl|more
  · exact False.elim (Special20.special_terminal h hp hi)
  rcases Finset.mem_insert.mp more with rfl|rest
  · exact False.elim (GramTail.erase_three_squares h hp hi)
  exact ⟨l,rest,h⟩

theorem semi_full56 : Semi (fun x => x∈full56) := by
  have H : VariableReg (fun _ : VectorAt 56 => ℝ ∙ (1:ℝ[X])) := by
    simpa only [augment,bot_sup_eq] using
      (VariableReg.extend (V := fun _ : VectorAt 56 => ⊥) (p := fun _ => 1)
        variable_zero (Rows.fixed 1) (Short.fixed 1))
  have J : VariableReg (fun _ : VectorAt 56 => initial) :=
    VariableReg.extend H (Rows.fixed X) (Short.fixed X)
  exact (make_rows 56).zero.neg.and (semi_output 8 J (fun _=> bounded_initial) make_rows make_short)

theorem semi_words (S : Finset GateWord) : Semi (fun x => x ∈ wordUnion56 S) := by
  have hs (l : GateWord) : Semi (word56 l) :=
    (make_rows 56).zero.neg.and (history_semialgebraic l make_rows make_short)
  exact ((Semi.all_finset S (p := fun l x => ¬word56 l x) fun l _ => (hs l).neg).neg).congr
    fun x => by classical simp [wordUnion56]

theorem original_minus_58 (cert : Table56.sieve table60 8 []=true) :
    Thin (full56 \ wordUnion56 restored58) := by
  apply thin_of_dependent (semi_full56.and (semi_words _).neg)
  rintro x ⟨⟨h56,V,h,hp⟩,no⟩ hi
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height x) h56
  have he : (fun i : Fin 57 => (make x).coeff i.val)=x := funext (make_get x)
  obtain ⟨l,hl,hh⟩ := original_to_restored h hp hd (he.symm ▸ hi) cert
  exact no ⟨l,hl,h56,V,hh,hp⟩

/-- Outside the original 32 named histories the entire real eight-product image
of exact degree 56, including its exceptional realizations, is contained in one
proper real polynomial zero-set even after taking closure. -/
theorem original_minus_32 (cert : Table56.sieve table60 8 []=true) :
    Thin (full56 \ wordUnion56 listed32) := by
  obtain ⟨f,hf,af,ef⟩ := original_minus_58 cert
  obtain ⟨g,hg,ag,eg⟩ := restored_minus_32_thin
  refine ⟨fun x=> f x*g x,hf.mul hg,(af.and ag).mono (fun _ h=>mul_ne_zero h.1 h.2),?_⟩
  have hsub : full56 \ wordUnion56 listed32 ⊆
      (full56 \ wordUnion56 restored58)∪(wordUnion56 restored58 \ wordUnion56 listed32) := by
    rintro x ⟨h,n⟩;by_cases h₀ : x∈wordUnion56 restored58
    · exact Or.inr ⟨h₀,n⟩
    exact Or.inl ⟨h,h₀⟩
  intro x hx
  have hu := closure_mono hsub hx
  rw [closure_union] at hu
  exact mul_eq_zero.mpr (hu.imp (ef x) (eg x))

#print axioms original_to_restored
#print axioms original_minus_32
end
end MF25.ChapterSix.UpperComplete
end

-- OriginalDensity.lean
section
namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open StructureCompetition.RealProjection MeasureTheory MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 16384
private theorem listed32_eight : ∀ l∈listed32, l.length=8 := by decide +kernel
theorem listed32_subset_full : wordUnion56 listed32 ⊆ full56 := by
  rintro x ⟨l,hl,hn,V,h,hp⟩
  exact ⟨hn,V,listed32_eight _ hl ▸ h.program,hp⟩
/-- Exact Euclidean-density equivalence for degree-56 coefficient vectors in the
original eight-product program. The right side uses genuine chronological
GateHistory images, not an assumed covering by a free parameter chart. -/
theorem original_density_iff_words (cert : Table56.sieve table60 8 []=true) :
    Dense full56 ↔ Dense (wordUnion56 listed32) := by
  constructor
  · intro hf
    have H := interior_eq_empty_iff_dense_compl.mp (original_minus_32 cert).empty
    apply (hf.inter_of_isOpen_right H isClosed_closure.isOpen_compl).mono
    rintro x ⟨hx,ho⟩
    by_contra hn
    exact ho (subset_closure ⟨hx,hn⟩)
  · exact fun h=>h.mono listed32_subset_full
#print axioms original_density_iff_words
end
end MF25.ChapterSix.UpperComplete
end

-- UnlistedWord.lean
section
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
end
