import GapTotals
import VertexBridge
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Finset BigOperators
noncomputable section
open Classical
attribute [local irreducible] orderedHeight
variable {C:Type*} [TopologicalSpace C] [Nonempty C]
theorem vertex_iff_two (W:Fin 35→Set Slice3) (x:Slice3):
    x∈allVertices W ↔ 2≤(wallIndices W x).card:=by
  constructor
  · intro hx
    obtain ⟨p,hp⟩:=Set.mem_iUnion.mp hx
    exact Finset.one_lt_card.mpr ⟨p.val.1,mem_wallIndices.mpr hp.1,p.val.2,mem_wallIndices.mpr hp.2,p.property.ne⟩
  · intro hc
    obtain ⟨a,ha,b,hb,ne⟩:=Finset.one_lt_card.mp hc
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact pair_subset_vertices W a b lt ⟨mem_wallIndices.mp ha,mem_wallIndices.mp hb⟩
    · exact pair_subset_vertices W b a gt ⟨mem_wallIndices.mp hb,mem_wallIndices.mp ha⟩
theorem weighted_vertices_980 (W:Fin 35→Set Slice3) (V:Finset Slice3)
    (vx:∀ x,x∈V ↔ x∈allVertices W)
    (h2:({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770)
    (h4:({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70)
    (hc:V.card=840) :
    ∑ x∈V,((wallIndices W x).card-1)=980:=by
  let V2:=V.filter (fun x=>(wallIndices W x).card=2)
  let V4:=V.filter (fun x=>(wallIndices W x).card=4)
  have sel(k:ℕ):(↑(V.filter (fun x=>(wallIndices W x).card=k)):Set Slice3)={x∈allVertices W|(wallIndices W x).card=k}:=by ext;simp[vx]
  have t2:V2.card=770:=by rwa[←sel,Set.ncard_coe_finset] at h2
  have t4:V4.card=70:=by rwa[←sel,Set.ncard_coe_finset] at h4
  have dj:Disjoint V2 V4:=by apply Finset.disjoint_left.mpr;intro x hx hy;have h:=(mem_filter.mp hx).2;have e:=(mem_filter.mp hy).2;omega
  have eq:V2∪V4=V:=Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (by rw [Finset.card_union_of_disjoint dj,t2,t4,hc])
  rw [←eq,Finset.sum_union dj,Finset.sum_const_nat (fun x (hx:x∈V2)=>show (wallIndices W x).card-1=1 by rw[(mem_filter.mp hx).2]),
    Finset.sum_const_nat (fun x (hx:x∈V4)=>show (wallIndices W x).card-1=3 by rw[(mem_filter.mp hx).2]),t2,t4]
theorem physical_gap_totals (G:Fin 35→C→ℝ)(W:Fin 35→Set Slice3)
    (F:C×ℝ→Slice3)(fi:Function.Injective F)
    (sur:∀ t,∀ x∈W t,∃ p,F p=x)
    (wall:∀ (t:Fin 35)(p:C×ℝ),F p∈W t ↔ p.2=G t p.1)
    (h2:({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770)
    (h4:({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70)
    (hV:(allVertices W).ncard=840) :
    (∀ j,(gapHoles G j).Finite) ∧ ∑ j:Fin 34,(gapHoles G j).ncard=980:=by
  have fl: (allVertices W).Finite:=Set.finite_of_ncard_ne_zero (by omega)
  let V:=fl.toFinset
  have vx(x:Slice3):x∈V ↔ x∈allVertices W:=fl.mem_toFinset
  let E:=Function.invFun F
  have left: Function.LeftInverse E F:=Function.leftInverse_invFun fi
  have back(x:Slice3)(hx:x∈V):F (E x)=x:=by
    obtain ⟨p,hp⟩:=Set.mem_iUnion.mp ((vx x).mp hx)
    obtain ⟨w,rfl⟩:=sur p.val.1 x hp.1
    rw[left]
  have inj:Set.InjOn E ↑V:= fun x hx y hy h=>(back x hx).symm.trans ((congrArg F h).trans (back y hy))
  have ind(p:C×ℝ):tieLabels G p=wallIndices W (F p):=by
    ext t
    simp only[tieLabels,mem_filter,Finset.mem_univ,true_and,mem_wallIndices,wall]
    exact eq_comm
  have vm(p:C×ℝ):p∈V.image E ↔ 2≤(tieLabels G p).card:=by
    rw[ind,←vertex_iff_two]
    constructor
    · intro hp;obtain ⟨x,hx,rfl⟩:=mem_image.mp hp;rw[back x hx];exact (vx x).mp hx
    · intro h;exact mem_image.mpr ⟨F p,(vx _).mpr h,left p⟩
  obtain ⟨fin,total⟩:=gap_totals G (V.image E) vm
  refine ⟨fin,?_⟩
  rw[total,Finset.sum_image inj]
  have vc:V.card=840:=by rwa[Set.ncard_eq_toFinset_card _ fl] at hV
  convert weighted_vertices_980 W V vx h2 h4 vc using 1
  exact Finset.sum_congr rfl fun x hx=>by rw[ind,back _ hx]
#print axioms physical_gap_totals
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
