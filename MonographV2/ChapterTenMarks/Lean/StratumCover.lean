import StratumWitness
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology Perturbed.Chamber
noncomputable section
open Classical
theorem wall_classes_exhaust (W:Fin 35→Set Slice3)
    (h2:({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770)
    (h4:({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70)
    (hv:(allVertices W).ncard=840) (x:Slice3):
    let n:=(wallIndices W x).card
    n=0 ∨ n=1 ∨ n=2 ∨ n=4 :=by
  dsimp only
  have fin:(allVertices W).Finite:=Set.finite_of_ncard_ne_zero (by omega)
  let V:=fin.toFinset
  have vc:V.card=840:=by rwa [Set.ncard_eq_toFinset_card _ fin] at hv
  have vx (x:Slice3):x∈V ↔ x∈allVertices W:=fin.mem_toFinset
  let V2:=V.filter (fun x=>(wallIndices W x).card=2)
  let V4:=V.filter (fun x=>(wallIndices W x).card=4)
  have select(k:ℕ) : (↑(V.filter (fun x=>(wallIndices W x).card=k)):Set Slice3)={x∈allVertices W|(wallIndices W x).card=k}:=by ext;simp[vx]
  have v2:V2.card=770:=by rwa [←select,Set.ncard_coe_finset] at h2
  have v4:V4.card=70:=by rwa [←select,Set.ncard_coe_finset] at h4
  have dj:Disjoint V2 V4:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have a:=(Finset.mem_filter.mp hx).2;have b:=(Finset.mem_filter.mp hy).2;omega
  have eq:V2∪V4=V:=Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (by rw [Finset.card_union_of_disjoint dj,v2,v4,vc])
  by_cases e:1<(wallIndices W x).card
  · obtain ⟨a,ha,b,hb,ne⟩:=Finset.one_lt_card.mp e
    have xv:x∈allVertices W:=by
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact pair_subset_vertices W a b lt ⟨mem_wallIndices.mp ha,mem_wallIndices.mp hb⟩
      · exact pair_subset_vertices W b a gt ⟨mem_wallIndices.mp hb,mem_wallIndices.mp ha⟩
    have xu:x∈V2∪V4:=eq.symm ▸ ((vx x).mpr xv)
    rcases Finset.mem_union.mp xu with h|h
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp h).2))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mp h).2))
  · omega
#print axioms wall_classes_exhaust
end
end Chapter10.WeakJacobian.Paper.Pert
