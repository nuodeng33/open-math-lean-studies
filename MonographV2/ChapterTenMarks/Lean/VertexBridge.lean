import OrdinaryVertices
import DoubleCount
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber
noncomputable section
open Classical in
def wallIndices (W:Fin 35→Set Slice3) (x:Slice3):Finset (Fin 35) := Finset.univ.filter (fun j=>x∈W j)
@[simp] theorem mem_wallIndices {W:Fin 35→Set Slice3} {x:Slice3} {j:Fin 35} :
    j∈wallIndices W x ↔ x∈W j := by
  classical
  simp [wallIndices]
abbrev CurvePairs := {p:Fin 35×Fin 35 // p.1 < p.2}
def allVertices (W:Fin 35→Set Slice3):Set Slice3:=⋃ p:CurvePairs,W p.1.1∩W p.1.2
theorem pair_subset_vertices (W:Fin 35→Set Slice3) (a b:Fin 35) (ab:a<b):W a∩W b⊆allVertices W :=
  Set.subset_iUnion (fun p:CurvePairs=>W p.val.1∩W p.val.2) (⟨(a,b),ab⟩:CurvePairs)
theorem geometry_vertex_count (W:Fin 35→Set Slice3)
    (hp:∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q})
    (hc:∀ a b c:Fin 35,a<b→b<c→eligible a b c→W a∩W b∩W c=∅)
    (special:∀ a b:Fin 35,a<b→(labels3 a∪labels3 b).card<5→∀ x∈W a∩W b,(wallIndices W x).card=4) :
    ({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770 ∧
    ({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70 ∧
    (allVertices W).ncard=840 := by
  classical
  have fl : (allVertices W).Finite := by
    apply Set.finite_iUnion
    intro i
    obtain ⟨p,q,_,eq⟩:=hp _ _ i.property
    rw [eq];exact (Set.finite_singleton _).insert _
  let V:=fl.toFinset
  have vx (x:Slice3): x∈V ↔ x∈allVertices W := fl.mem_toFinset
  have pair (a b:Fin 35) (ab:a<b):(V.filter (fun x=>a∈wallIndices W x ∧ b∈wallIndices W x)).card=2:=by
    obtain ⟨p,q,ne,e⟩:=hp a b ab
    have s: (↑(V.filter (fun x=>a∈wallIndices W x ∧ b∈wallIndices W x)):Set Slice3)=W a∩W b:=by
      ext x
      simp only [Finset.mem_coe,Finset.mem_filter,vx,mem_wallIndices,mem_inter_iff]
      exact ⟨And.right,fun h=>⟨pair_subset_vertices W a b ab h,h⟩⟩
    rw [←Set.ncard_coe_finset,s,e,Set.ncard_pair ne]
  have ordinary (x:Slice3)(h:x∈ordinaryVerts W):(wallIndices W x).card=2:=by
    obtain ⟨p,px⟩:=Set.mem_iUnion.mp h
    obtain ⟨ab,_⟩:= (Finset.mem_filter.mp p.property).2
    have eq:wallIndices W x={p.val.1,p.val.2}:=by
      ext j
      simp only [mem_wallIndices,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨ordinaryVertex_support W hc p x px j, fun e=> e.elim (fun e=>e ▸ px.1) (fun e=>e ▸ px.2)⟩
    rw [eq,Finset.card_pair ab.ne]
  have split (x:Slice3)(h:x∈allVertices W):x∈ordinaryVerts W ∨ (wallIndices W x).card=4 := by
    obtain ⟨i,ih⟩:=Set.mem_iUnion.mp h
    by_cases lt:(labels3 i.val.1∪labels3 i.val.2).card<5
    · exact Or.inr (special _ _ i.property lt x ih)
    · have oi:i.val∈ordinaryPairs:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property,by omega⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i.val,oi⟩,ih⟩)
  have size (x:Slice3)(hx:x∈V):(wallIndices W x).card=2 ∨ (wallIndices W x).card=4:=
    (split x ((vx x).mp hx)).imp (ordinary x) id
  have eqOrd:{x∈allVertices W|(wallIndices W x).card=2}=ordinaryVerts W:=by
    ext x
    constructor
    · intro hx;have h2 := hx.2;exact (split x hx.1).resolve_right (by omega)
    · intro h
      refine ⟨?_,ordinary x h⟩
      obtain ⟨p,px⟩:=Set.mem_iUnion.mp h
      exact pair_subset_vertices W _ _ (Finset.mem_filter.mp p.property).2.1 px
  have select (k:ℕ): (↑(V.filter (fun x=>(wallIndices W x).card=k)):Set Slice3)={x∈allVertices W|(wallIndices W x).card=k}:=by ext x;simp [vx]
  have ord:=ordinary_vertex_count W hp hc
  rw [←eqOrd,←select,Set.ncard_coe_finset] at ord
  obtain ⟨quad,tot⟩:=sphere_vertex_double_count V (wallIndices W) pair size ord
  rw [←select,←select,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact ⟨ord,quad,by rw [←fl.coe_toFinset,Set.ncard_coe_finset];exact tot⟩
#print axioms geometry_vertex_count
end
end Chapter10.WeakJacobian.Paper.Pert
