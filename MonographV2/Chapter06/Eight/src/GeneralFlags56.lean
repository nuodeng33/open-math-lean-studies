import MarkedIncidence
import ScalarFiber
namespace MF25.ChapterSix.FlagFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory MF25.ChapterSix.ZeroSlack MF25.ChapterSix.Marked MF25.ChapterSix.ScalarFiber
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def Good (P : VectorAt 56→Prop) := ∃ g : VectorAt 56→ℝ, IsPoly g ∧
    (∀ᵐ x ∂volume,g x≠0) ∧ ∀ x,g x≠0→P x
theorem Good.mono {P Q} (h : Good P) (m : ∀x,P x→Q x) : Good Q := by
  obtain ⟨g,hg,ha,hp⟩:=h
  exact ⟨g,hg,ha,fun x hn=>m x (hp x hn)⟩
theorem Good.all {ι : Type} [Fintype ι] {P : ι→VectorAt 56→Prop} (h : ∀i, Good (P i)) :
    Good (fun x=>∀i,P i x) := by
  classical
  choose g hg ha hp using h
  have res (s : Finset ι) : Good (fun x=>∀i∈s,P i x) := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _=>1,.const 1,ae_of_all _ (fun _=>one_ne_zero),by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,af,hh⟩:=ih
      exact ⟨fun x=>g i x*f x,(hg i).mul hf,((ha i).and af).mono (fun _ k=>mul_ne_zero k.1 k.2),
        by
          intro x hx j hj
          rcases (mul_ne_zero_iff.mp hx) with ⟨he,hs⟩
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact hp _ x he
          exact hh x hs j hj⟩
  exact (res Finset.univ).mono fun x k i=>k i (Finset.mem_univ i)
def options (l : GateWord) (x : VectorAt 56) (j n:ℕ) : Set ℝ :=
  {t | (make x).coeff 56≠0 ∧ relation l (make x) j n t}
theorem finite_options {l} (hl : l∈listed32) (j n) :
    Good (fun x=>(options l x j n).Finite) := by
  obtain ⟨g,hg,ha,hh⟩ := generic_scalar (combined_thin hl j n)
  refine ⟨g,hg,ha,fun x hx => (hh x hx).subset ?_⟩
  intro t ht
  have he : initialCoords (paste x t)=x := by funext i;simp [initialCoords,paste]
  simpa only [combined,options,Set.mem_ofPred_eq,he,paste,Fin.lastCases_last] using ht
def occurs (l : GateWord) (x : VectorAt 56) (w : GateWord) (V : Reg) : Prop :=
  ∃ U L, (make x).coeff 56≠0 ∧ Trail l U L ∧ make x∈U ∧ (w,V)∈L
private theorem span_columns {V D e} (r : GateRows V D e) :
    V = Submodule.span ℝ (Set.range (fun i : D => e i.val)) := by
  apply le_antisymm
  · intro p hp;rw [←r.reconstruct hp]
    exact Submodule.sum_mem _ (fun i hi=>mul_C_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact r.stored i i.property
theorem stage_finite {l} (hl:l∈listed32) (w : GateWord) :
    Good (fun x=>Set.Finite {V|occurs l x w V}) := by
  classical
  let D := gatePivots w
  have gg : Good (fun x=>∀ j:D,∀ n:Fin (j.val+1),(options l x j n).Finite) :=
    Good.all (fun i=>Good.all (fun n=>finite_options hl i.val n.val))
  apply gg.mono
  intro x ho
  let A := (j:D)→(n:Fin (j.val+1))→(options l x j n)
  have (j:D) (n:Fin (j.val+1)) : Finite (options l x j n) := (ho j n).to_subtype
  let build (a:A) := Submodule.span ℝ (Set.range (fun j:D=>make (fun n=> (a j n).val)))
  apply (Set.finite_range build).subset
  rintro V ⟨U,L,ht,tr,hp,hm⟩
  obtain ⟨_,_,hh,_⟩ := trail_funding tr
  obtain ⟨e,r,_⟩ := hh (w,V) hm
  have opt (j:D) (n:Fin (j.val+1)) : (e j).coeff n∈options l x j n :=
    ⟨ht,U,L,tr,hp,(w,V),hm,(row_iff r).mpr ⟨j.property,rfl⟩⟩
  let a : A := fun j n=>⟨_,opt j n⟩
  refine ⟨a,?_⟩
  have hr : GateRows V D e := r
  have he : (fun j:D=>make (fun n:Fin (j.val+1)=>(a j n).val))=(fun j:D=>e j.val) := by
    funext j
    exact make_inv (Nat.lt_succ_of_le (hr.bound j j.property))
  exact (congrArg (fun b:D→ℝ[X]=>Submodule.span ℝ (Set.range b)) he).trans (span_columns hr).symm
#print axioms stage_finite
end
end MF25.ChapterSix.FlagFiber

namespace MF25.ChapterSix.FlagFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory MF25.ChapterSix.ZeroSlack
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def chronology : GateWord→List GateWord
  | [] => [[]]
  | g::l => (g::l)::chronology l
theorem trail_labels {l V L} (h:Trail l V L) : L.map Prod.fst=chronology l := by
  induction h with
  | start=>rfl
  | push _ _ _ _ _ _ _ _ ih=> simp only [List.map_cons,chronology,ih]
private theorem finite_lists {α : Type} (S:Set α) (hs:S.Finite) (m:ℕ) :
    Set.Finite {L:List α|L.length=m ∧ ∀a∈L,a∈S} := by
  induction m with
  | zero =>
    apply (Set.finite_singleton ([]:List α)).subset
    intro L ⟨h,_⟩;exact Set.mem_singleton_iff.mpr (List.length_eq_zero_iff.mp h)
  | succ m ih=>
    apply ((hs.prod ih).image (fun p:α×List α=>p.1::p.2)).subset
    rintro L ⟨hn,hm⟩
    cases L with
    | nil=>simp at hn
    | cons a l=>
      exact ⟨(a,l),⟨hm _ List.mem_cons_self,by simpa using hn,fun b hb=>hm _ (List.mem_cons_of_mem a hb)⟩,rfl⟩
def flags (l:GateWord) (x:VectorAt 56) : Set (List (GateWord×Reg)) :=
  {L| ∃ V, (make x).coeff 56≠0 ∧ Trail l V L ∧ make x∈V}
theorem flag_finite {l:GateWord} (hl:l∈listed32) : Good (fun x=>(flags l x).Finite) := by
  classical
  let D := (chronology l).toFinset
  have g : Good (fun x=>∀w:D,Set.Finite {V|occurs l x w V}) :=
    Good.all (fun w=>stage_finite hl w)
  apply g.mono
  intro x h
  let pool (w:D) : Set (GateWord×Reg) := (fun V:Reg=>(w.val,V)) '' {V|occurs l x w V}
  have hfin : (⋃w:D,pool w).Finite := Set.finite_iUnion (fun w=>(h w).image _)
  apply (finite_lists _ hfin (chronology l).length).subset
  rintro L ⟨V,he,tr,hp⟩
  have hk := trail_labels tr
  refine ⟨by simpa only [List.length_map] using congrArg List.length hk,?_⟩
  rintro ⟨w,W⟩ hm
  have hw : w∈D := by
    apply List.mem_toFinset.mpr;rw [←hk];exact List.mem_map.mpr ⟨(w,W),hm,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩,W,⟨V,L,he,tr,hp,hm⟩,rfl⟩
/-- One proper algebraic exception suffices for all 32 histories. Each element of
the fiber is the entire sequence of register subspaces, not a raw parameter tuple. -/
theorem thirty_two_finite :
    ∃ g : VectorAt 56→ℝ, IsPoly g ∧ (∀ᵐ x ∂volume,g x≠0) ∧
        ∀ x,g x≠0→∀l∈listed32,(flags l x).Finite := by
  have all := Good.all (fun l:listed32=>flag_finite l.property)
  exact all.mono fun x h l hl=>h ⟨l,hl⟩
#print axioms thirty_two_finite
end
end MF25.ChapterSix.FlagFiber
