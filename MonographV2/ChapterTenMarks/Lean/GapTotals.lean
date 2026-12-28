import GapPresence
import GapMultiplicity
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Finset BigOperators
noncomputable section
open Classical
attribute [local irreducible] orderedHeight
variable {C:Type*} [TopologicalSpace C]
theorem gap_totals (f:Fin 35→C→ℝ) (V:Finset (C×ℝ)) (hv:∀ p,p∈V ↔ 2≤(tieLabels f p).card) :
    (∀ j,(gapHoles f j).Finite) ∧
    ∑ j:Fin 34,(gapHoles f j).ncard=∑ p∈V,((tieLabels f p).card-1):=by
  let cut(j:Fin 34):=V.filter (fun p=>adjacentAt f j p)
  have eq(j:Fin 34):gapHoles f j=↑((cut j).image Prod.fst):=by
    ext z
    constructor
    · intro e
      let y:=orderedHeight f (lowerIndex j) z
      have hj:adjacentAt f j (z,y):=⟨rfl,e.symm⟩
      exact Finset.mem_image.mpr ⟨(z,y),mem_filter.mpr ⟨(hv _).mpr (adjacent_requires_two _ _ _ hj),hj⟩,rfl⟩
    · intro e
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp e
      have h:= (mem_filter.mp hp).2
      exact h.1.trans h.2.symm
  have count(j:Fin 34):(gapHoles f j).ncard=(cut j).card:=by
    rw[eq,Set.ncard_coe_finset]
    apply Finset.card_image_of_injOn
    intro p hp q hq e
    obtain ⟨p1,_⟩:=(mem_filter.mp hp).2
    obtain ⟨q1,_⟩:=(mem_filter.mp hq).2
    exact Prod.ext e ((p1.symm.trans (congrArg (orderedHeight f (lowerIndex j)) e)).trans q1)
  refine ⟨fun j=>eq j ▸ Finset.finite_toSet _,?_⟩
  calc
    _=∑ j:Fin 34,(cut j).card:=Finset.sum_congr rfl (fun j _=>count j)
    _=∑ j:Fin 34,∑ p∈V,if adjacentAt f j p then (1:ℕ) else 0:=by simp [cut,Finset.sum_boole]
    _=∑ p∈V,∑ j:Fin 34,if adjacentAt f j p then (1:ℕ) else 0:=Finset.sum_comm
    _=∑ p∈V,((tieLabels f p).card-1):=Finset.sum_congr rfl fun p _=>by simp only [Finset.sum_boole,adjacent_count,Nat.cast_id]
#print axioms gap_totals
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
