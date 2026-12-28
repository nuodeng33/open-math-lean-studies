import EdgeCount
import CylinderBridge
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology Perturbed.Chamber
noncomputable section
open Classical
theorem sphere_stratum_witnesses (W:Fin 35→Set Slice3) (r:ℝ) (hr:0<r)
    (rad:∀ t,∀ x∈W t,radiusSq x=r^2)
    (circ:∀ t,Nonempty (circleSet r ≃ₜ W t))
    (nonpol:∀ t,∀ x∈W t,0<(x 1)^2+(x 2)^2)
    (o:({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770)
    (q:({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70)
    (v:(allVertices W).ncard=840):
    (∃ x,radiusSq x=r^2 ∧ (wallIndices W x).card=0) ∧
    (∀ t,∃ x∈W t,(wallIndices W x).card=1) ∧
    (∃ x,radiusSq x=r^2 ∧ (wallIndices W x).card=2) ∧
    (∃ x,radiusSq x=r^2 ∧ (wallIndices W x).card=4) :=by
  have positive(k n:ℕ)(hn:0<n)(a:({x∈allVertices W|(wallIndices W x).card=k}:Set Slice3).ncard=n):
      ∃ x,radiusSq x=r^2 ∧ (wallIndices W x).card=k :=by
    have nz:({x∈allVertices W|(wallIndices W x).card=k}:Set Slice3).Nonempty := by
      by_contra! e
      rw [e,Set.ncard_empty] at a;omega
    obtain ⟨x,hv,eq⟩:=nz
    obtain ⟨p,hp⟩:=Set.mem_iUnion.mp hv
    exact ⟨x,rad p.val.1 x hp.1,eq⟩
  refine ⟨?_,?_,positive 2 770 (by decide) o,positive 4 70 (by decide) q⟩
  · let x:Slice3:=![r,0,0]
    have hx:(wallIndices W x)=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t h
      have ne:=nonpol t x (mem_wallIndices.mp h)
      norm_num [x] at ne
    exact ⟨x,by simp[radiusSq,x,Fin.sum_univ_three],by simp[hx]⟩
  intro t
  let z:circleSet r:=⟨(r,0),by change r^2+(0:ℝ)^2=r^2;simp⟩
  obtain ⟨E⟩:=punctured_circle_equiv r hr z
  let j (a:ℝ):Slice3 := ((circ t).some (E.symm a).val).val
  have ji: Function.Injective j:=Subtype.val_injective.comp ((circ t).some.injective.comp (Subtype.val_injective.comp E.symm.injective))
  have inf:(Set.range j).Infinite:=Set.infinite_range_of_injective ji
  have fin:(allVertices W).Finite:= Set.finite_of_ncard_ne_zero (by omega)
  have ns:¬ Set.range j⊆allVertices W:=fun sub=>inf (fin.subset sub)
  obtain ⟨x,hx,hv⟩:=Set.not_subset.mp ns
  obtain ⟨a,rfl⟩:=hx
  have xt:j a∈W t:=((circ t).some (E.symm a).val).property
  have single:wallIndices W (j a)={t}:=by
    ext i
    rw [mem_wallIndices,Finset.mem_singleton]
    constructor
    · intro xi
      by_contra! ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hv (pair_subset_vertices W i t lt ⟨xi,xt⟩)
      · exact hv (pair_subset_vertices W t i gt ⟨xt,xi⟩)
    · rintro rfl;exact xt
  exact ⟨j a,xt,by simp[single]⟩
#print axioms sphere_stratum_witnesses
end
end Chapter10.WeakJacobian.Paper.Pert
