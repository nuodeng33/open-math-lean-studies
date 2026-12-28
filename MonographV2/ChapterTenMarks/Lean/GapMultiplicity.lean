import BandSets
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Finset
noncomputable section
open Classical
attribute [local irreducible] orderedHeight
variable {C:Type*} [TopologicalSpace C]
set_option linter.unusedSectionVars false
def tieLabels (f:Fin 35→C→ℝ)(p:C×ℝ):Finset (Fin 35):=Finset.univ.filter (fun i=>f i p.1=p.2)
def adjacentAt (f:Fin 35→C→ℝ)(j:Fin 34)(p:C×ℝ) : Prop :=
  orderedHeight f (lowerIndex j) p.1=p.2 ∧ orderedHeight f (upperIndex j) p.1=p.2
theorem split_labels (f:Fin 35→C→ℝ)(p:C×ℝ):
    (weakLowerLabels f p.1 p.2).card=(lowerLabels f p.1 p.2).card+(tieLabels f p).card:=by
  have un: weakLowerLabels f p.1 p.2=lowerLabels f p.1 p.2 ∪ tieLabels f p:=by
    ext i;simp only [weakLowerLabels,lowerLabels,tieLabels,Finset.mem_union,mem_filter,Finset.mem_univ,true_and]
    exact le_iff_lt_or_eq
  have dis: Disjoint (lowerLabels f p.1 p.2) (tieLabels f p):=by
    apply Finset.disjoint_left.mpr
    intro i h e;exact (mem_filter.mp h).2.ne (mem_filter.mp e).2
  rw[un,card_union_of_disjoint dis]
theorem adjacent_iff_count (f:Fin 35→C→ℝ)(j:Fin 34)(p:C×ℝ):
    adjacentAt f j p ↔ (lowerLabels f p.1 p.2).card≤j.val ∧
    j.val+1<(lowerLabels f p.1 p.2).card+(tieLabels f p).card:=by
  rw[adjacentAt,label_count_at_tie,label_count_at_tie,split_labels]
  unfold lowerIndex upperIndex
  simp only
  omega
theorem adjacent_requires_two (f:Fin 35→C→ℝ)(j:Fin 34)(p:C×ℝ)(hh:adjacentAt f j p):2≤(tieLabels f p).card:=by
  obtain ⟨_,_⟩ :=(adjacent_iff_count f j p).mp hh;omega
theorem adjacent_count (f:Fin 35→C→ℝ)(p:C×ℝ):
    (Finset.univ.filter (fun j:Fin 34=>adjacentAt f j p)).card=(tieLabels f p).card-1:=by
  let L:=(lowerLabels f p.1 p.2).card
  let M:=(tieLabels f p).card
  have bound:L+M≤35:=by
    rw[←split_labels];simpa using card_le_univ (weakLowerLabels f p.1 p.2)
  let S:=Finset.univ.filter (fun j:Fin 34=>adjacentAt f j p)
  have char(j:Fin 34):j∈S ↔ L≤j.val ∧ j.val+1<L+M:=by
    simpa [S] using adjacent_iff_count f j p
  let e:↥S ≃ Fin (M-1):={
    toFun := fun j=>⟨j.val.val-L,by obtain ⟨a,b⟩:=(char _).mp j.property;omega⟩
    invFun := fun i=> ⟨⟨L+i.val,by omega⟩,(char _).mpr (by simp only;constructor <;> omega)⟩
    left_inv := fun j=>by apply Subtype.ext;apply Fin.ext;dsimp;obtain ⟨a,b⟩:=(char _).mp j.property;omega
    right_inv := fun i=>by apply Fin.ext;dsimp;omega }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e
#print axioms adjacent_count
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
