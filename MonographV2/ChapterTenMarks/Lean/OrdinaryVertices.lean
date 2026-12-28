import OrdinaryPairTable
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber
noncomputable section
abbrev OrdPairs := ↥ordinaryPairs
def ordinaryVerts (W:Fin 35→Set Slice3):Set Slice3:=⋃ p:OrdPairs,W p.1.1∩W p.1.2
theorem ordinaryVertex_support (W:Fin 35→Set Slice3)
    (hc:∀ a b c:Fin 35,a<b→b<c→eligible a b c→W a∩W b∩W c=∅)
    (p:OrdPairs) (x:Slice3) (px:x∈W p.1.1∩W p.1.2) (j:Fin 35) (jx:x∈W j) :
    j=p.1.1 ∨ j=p.1.2 :=by
  obtain ⟨ab,he⟩:=Finset.mem_filter.mp p.property|>.2
  by_contra! ne
  have bound:5≤(labels3 p.1.1∪labels3 p.1.2∪labels3 j).card :=
    he.trans (Finset.card_le_card Finset.subset_union_left)
  rcases lt_or_gt_of_ne ne.1 with ja|aj
  · have e:=hc j _ _ ja ab ((eligible_union j _ _ ja ab).mpr (by simpa [Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using bound))
    have bad:x∈(W j∩W p.1.1∩W p.1.2):=⟨⟨jx,px.1⟩,px.2⟩
    rw [e] at bad;exact bad
  · rcases lt_or_gt_of_ne ne.2 with jb|bj
    · have e:=hc _ j _ aj jb ((eligible_union _ j _ aj jb).mpr (by simpa [Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using bound))
      have bad:x∈(W p.1.1∩W j∩W p.1.2):=⟨⟨px.1,jx⟩,px.2⟩
      rw [e] at bad;exact bad
    · have e:=hc _ _ j ab bj ((eligible_union _ _ j ab bj).mpr bound)
      have bad:x∈(W p.1.1∩W p.1.2∩W j):=⟨px,jx⟩
      rw [e] at bad;exact bad
theorem ordinary_vertex_count (W:Fin 35→Set Slice3)
    (hp:∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q})
    (hc:∀ a b c:Fin 35,a<b→b<c→eligible a b c→W a∩W b∩W c=∅) :
    (ordinaryVerts W).ncard=770 := by
  classical
  have lt (i:OrdPairs): i.val.1 < i.val.2 :=(Finset.mem_filter.mp i.property).2.1
  choose p q pq pts using fun i:OrdPairs=>hp _ _ (lt i)
  let V (i:OrdPairs):Finset Slice3:={p i,q i}
  have ve(i:OrdPairs): (V i:Set Slice3)=W i.1.1∩W i.1.2:=by rw [pts];simp [V]
  have ds:(↑(Finset.univ:Finset OrdPairs):Set OrdPairs).PairwiseDisjoint V:=by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have xi:x∈W i.1.1∩W i.1.2:=by rwa [←ve]
    have xj:x∈W j.1.1∩W j.1.2:=by rwa [←ve]
    have h1:=ordinaryVertex_support W hc i x xi _ xj.1
    have h2:=ordinaryVertex_support W hc i x xi _ xj.2
    have il:=lt i;have jl:=lt j
    apply ij;apply Subtype.ext;apply Prod.ext <;> omega
  have se : ordinaryVerts W=((Finset.univ.biUnion V:Finset Slice3):Set Slice3):=by
    ext x
    simp only [ordinaryVerts,Set.mem_iUnion,Finset.mem_coe,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact exists_congr (fun i=>show x∈W i.1.1∩W i.1.2 ↔ x∈V i by rw [←ve];rfl)
  rw [se,Set.ncard_coe_finset,Finset.card_biUnion ds]
  have c (i:OrdPairs):(V i).card=2:=by simp [V,pq]
  simp_rw [c]
  simp [OrdPairs,ordinaryPairs_card]
#print axioms ordinary_vertex_count
end
end Chapter10.WeakJacobian.Paper.Pert
