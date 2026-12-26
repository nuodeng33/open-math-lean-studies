import Table56Sieve
import TripleSquareTail
import RestoredHistories56
import Special20History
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
