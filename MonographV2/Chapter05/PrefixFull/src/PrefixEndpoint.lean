import PrefixBounds
import PrefixFourthCut
import PrefixRankRows
import PrefixUpperPart2
import PrefixUpperPart3

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.AlgebraicBoundary
open MultiplicationBudget.DropUnion
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section

variable {m r h j n b : ℕ} {V : Space ℝ} {A : Set CutMat} {p : ℝ[X]}

theorem FamilyHistory.run (H : FamilyHistory A b n V) (suffix : Capped b V j p) :
    Capped b (inputs ℝ) (n+j) p := by
  induction H generalizing j with
  | start => simpa using suffix
  | @step n V f g _ left right bound _ ih =>
    rw [show n+1+j=n+(j+1) by omega]
    exact ih (.gate left right bound suffix)

theorem family_outputs_are_exact (hr : 0<r) : familyOutputs A m r ⊆ exactOutputs m r := by
  rw [exact_of_positive hr]
  rintro y ⟨n,hn,b,V,p,H,hp,hd,rfl⟩
  exact ⟨p,n,hn,(H.run (.finish hp)).computes,hd,fun _ => rfl⟩

theorem UpperFamily.algebraic (w : UpperFamily m r h) (hr : 0<r) : r ≤ D m := by
  obtain ⟨A,_,_,_,hopen⟩ := w
  exact (D_greatest m).2 (of_open isOpen_interior hopen
    (interior_subset.trans (family_outputs_are_exact hr)))

/-- Ranks of the displayed witness charts and their selected continuation
columns, including the final linear combination. -/
theorem witness_rank_table :
    RankPair Witness6.output 9 33 24 ∧ RankPair Witness7.output 9 45 36 ∧
    RankPair Witness8.output 5 57 52 ∧ RankPair Witness9.output 6 73 67 ∧
    RankPair Witness10.output 6 89 83 ∧ RankPair Witness11.output 6 109 103 :=
  ⟨witness_rank 9 Witness6.checked_inverse,witness_rank 9 Witness7.checked_inverse,
    witness_rank 5 Witness8.checked_inverse,witness_rank 6 Witness9.checked_inverse,
    witness_rank 6 Witness10.checked_inverse,witness_rank 6 Witness11.checked_inverse⟩

/-- The six algebraic degrees in the printed table. The lower and upper
bounds use the same exact real coefficient-space model. -/
theorem algebraic_table :
    D 6 = 32 ∧ D 7 = 44 ∧ D 8 = 56 ∧ D 9 = 72 ∧ D 10 = 88 ∧ D 11 = 108 := by
  obtain ⟨h6,h7,h8,h9,h10,h11⟩ := algebraic_ceiling
  obtain ⟨w6,w7,w8,w9,w10,w11⟩ := six_actual_upper_families
  exact ⟨le_antisymm h6 (w6.algebraic (by decide)),le_antisymm h7 (w7.algebraic (by decide)),
    le_antisymm h8 (w8.algebraic (by decide)),le_antisymm h9 (w9.algebraic (by decide)),
    le_antisymm h10 (w10.algebraic (by decide)),le_antisymm h11 (w11.algebraic (by decide))⟩

def PrefixMinimum (m r h : ℕ) := IsLeast {q | UpperFamily m r q} h

lemma least_of_family (w : UpperFamily m r h) (lower : RequiredDimension m r h) :
    PrefixMinimum m r h := by
  refine ⟨w,?_⟩
  rintro q ⟨A,hs,hd,_,hopen⟩
  exact (lower r le_rfl A hs hopen).trans hd

/-- The actual minima among semialgebraic families of realizable cut
spaces, allowing all target-dependent choices and arbitrary continuations. -/
theorem prefix_freedom_table :
    PrefixMinimum 6 (D 6) 9 ∧ PrefixMinimum 7 (D 7) 9 ∧
    PrefixMinimum 8 (D 8) 5 ∧ PrefixMinimum 9 (D 9) 6 ∧
    PrefixMinimum 10 (D 10) 6 ∧ PrefixMinimum 11 (D 11) 6 := by
  obtain ⟨h6,h7,h8,h9,h10,h11⟩ := algebraic_table
  rw [h6,h7,h8,h9,h10,h11]
  obtain ⟨v6,v7,v8,v9,v10,v11⟩ := lower_at_algebraic_floors
  obtain ⟨w6,w7,w8,w9,w10,w11⟩ := six_actual_upper_families
  exact ⟨least_of_family w6 v6,least_of_family w7 v7,least_of_family w8 v8,
    least_of_family w9 v9,least_of_family w10 v10,least_of_family w11 v11⟩

/-- Minimize the dimension of a set of spaces with no duplicates.
Each admissible space has a unique orthogonal projector. -/
lemma PrefixMinimum.intrinsic (least : PrefixMinimum m r h) : MenuMinimum m r h := by
  have lower {d : ℕ} (ok : Menu m r d) : h ≤ d := by
    obtain ⟨A,semi,dim,realize,op⟩ := ok
    exact least.2 ⟨A,semi,dim.le,fun P hp => (realize P hp).2,op⟩
  refine ⟨?_,fun _ hq => lower hq⟩
  obtain ⟨A,semi,dim,realize,op⟩ := least.1
  obtain ⟨canon,bound⟩ := canonical_dimension semi
  have hit (Q : CutMat) (hq : Q∈canonical A) :
      Projector Q ∧ ∃ W : Space ℝ, FamilyHistory (canonical A) r 4 W ∧ CutRep W Q := by
    obtain ⟨⟨P,S⟩,⟨hp,hs⟩,eq⟩ := hq
    change S=Q at eq
    subst S
    obtain ⟨W,H,rep⟩ := realize P hp
    exact ⟨hs.projection,W,history_canonical.mpr H,hs.same_range.mp rep⟩
  have opens : (interior (familyOutputs (canonical A) m r)).Nonempty := by
    rwa [canonical_outputs]
  have atMost : Menu m r (dimension (canonical A)) :=
    ⟨canonical A,canon,rfl,hit,opens⟩
  rwa [show h=dimension (canonical A) from le_antisymm (lower atMost) (bound.trans dim)]

theorem intrinsic_minima :
    MenuMinimum 6 (D 6) 9 ∧ MenuMinimum 7 (D 7) 9 ∧
    MenuMinimum 8 (D 8) 5 ∧ MenuMinimum 9 (D 9) 6 ∧
    MenuMinimum 10 (D 10) 6 ∧ MenuMinimum 11 (D 11) 6 := by
  obtain ⟨a,b,c,d,e,f⟩ := prefix_freedom_table
  exact ⟨a.intrinsic,b.intrinsic,c.intrinsic,d.intrinsic,e.intrinsic,f.intrinsic⟩

theorem no_finite_affine_open (T : Finset CutMat) :
    (30≤r → interior (familyOutputs (finiteAffineFamily T) 6 r)=∅) ∧
    (42≤r → interior (familyOutputs (finiteAffineFamily T) 7 r)=∅) ∧
    (55≤r → interior (familyOutputs (finiteAffineFamily T) 8 r)=∅) ∧
    (70≤r → interior (familyOutputs (finiteAffineFamily T) 9 r)=∅) ∧
    (85≤r → interior (familyOutputs (finiteAffineFamily T) 10 r)=∅) := by
  obtain ⟨hA,hd⟩ := finiteAffineFamily_dim T
  exact two_parameters_no_open _ hA hd

/-- Even the closures of the actual affine-menu images have empty
interior throughout the printed ranges. In particular no menu is dense. -/
theorem finite_affine_nowhere_dense (T : Finset CutMat) :
    (30≤r → interior (closure (familyOutputs (finiteAffineFamily T) 6 r))=∅) ∧
    (42≤r → interior (closure (familyOutputs (finiteAffineFamily T) 7 r))=∅) ∧
    (55≤r → interior (closure (familyOutputs (finiteAffineFamily T) 8 r))=∅) ∧
    (70≤r → interior (closure (familyOutputs (finiteAffineFamily T) 9 r))=∅) ∧
    (85≤r → interior (closure (familyOutputs (finiteAffineFamily T) 10 r))=∅) := by
  obtain ⟨hA,hd⟩ := finiteAffineFamily_dim T
  exact two_parameters_nowhere_dense _ hA hd

#print axioms finite_affine_nowhere_dense
#print axioms witness_rank_table
#print axioms algebraic_table
#print axioms prefix_freedom_table
#print axioms intrinsic_minima
#print axioms no_finite_affine_open
end
end MF25.PrefixFreedom
