import VertexBridge
import CircleCuts
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
open scoped BigOperators
noncomputable section
open Classical
def sphereEdgeCount (W:Fin 35→Set Slice3):ℕ:=
  ∑ i:Fin 35, Nat.card (ConnectedComponents {x:W i // x.val∉allVertices W})
theorem actual_edge_count_of_vertices (W:Fin 35→Set Slice3) (r:ℝ) (hr:0<r)
    (circ:∀ i,Nonempty (circleSet r ≃ₜ W i))
    (hp:∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q})
    (h2:({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770)
    (h4:({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70)
    (hv:(allVertices W).ncard=840) : sphereEdgeCount W=1820 :=by
  have fin: (allVertices W).Finite:=Set.finite_of_ncard_ne_zero (by omega)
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
  have cut (i:Fin 35):Nat.card (ConnectedComponents {x:W i // x.val∉allVertices W})=(V.filter (fun x=>x∈W i)).card:=by
    let S:=V.subtype (fun x=>x∈W i)
    have pt (j:Fin 35)(ne:i≠j): ∃ x, x∈allVertices W ∧ x∈W i :=by
      rcases lt_or_gt_of_ne ne with lt|gt
      · obtain ⟨p,_,_,e⟩:=hp i j lt
        have pW:p∈W i∩W j:=by rw[e];simp
        exact ⟨p,pair_subset_vertices W _ _ lt pW,pW.1⟩
      · obtain ⟨p,_,_,e⟩:=hp j i gt
        have pW:p∈W j∩W i:=by rw[e];simp
        exact ⟨p,pair_subset_vertices W _ _ gt pW,pW.2⟩
    have ex:∃ x,x∈allVertices W ∧ x∈W i:=by
      by_cases iz:i=0
      · exact pt 1 (by rw[iz];decide)
      · exact pt 0 iz
    obtain ⟨p,pV,pW⟩:=ex
    have sn:S.Nonempty:=⟨⟨p,pW⟩,Finset.mem_subtype.mpr ((vx _).mpr pV)⟩
    let e:{x:W i // x.val∉allVertices W} ≃ₜ {x:W i // x∉S}:=(Homeomorph.refl _).subtype (fun x=>by simp[S,vx])
    rw [card_components_congr e,real_circle_cut_count r hr (circ i).some S sn,Finset.card_subtype]
  have dbl:(∑ i:Fin 35,(V.filter (fun x=>x∈W i)).card) = ∑ x∈V,(wallIndices W x).card:=by
    calc
      _ = ∑ i:Fin 35,∑ x∈V, if x∈W i then (1:ℕ) else 0:=by simp [Finset.sum_boole]
      _ = ∑ x∈V,∑ i:Fin 35,if x∈W i then (1:ℕ) else 0:=Finset.sum_comm
      _ = _ :=by simp [Finset.sum_boole,wallIndices]
  unfold sphereEdgeCount
  simp_rw [cut]
  rw [dbl,←eq,Finset.sum_union dj,Finset.sum_const_nat (fun x hx=>(Finset.mem_filter.mp hx).2),
    Finset.sum_const_nat (fun x hx=>(Finset.mem_filter.mp hx).2),v2,v4]
#print axioms actual_edge_count_of_vertices
end
end Chapter10.WeakJacobian.Paper.Pert
