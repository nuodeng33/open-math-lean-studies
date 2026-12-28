import CylinderBridge
import CylinderCaps
import BandSets
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Cylinder
noncomputable section
open Classical
def sphereOffWalls (W:Fin 35→Set Slice3)(r:ℝ):Set Slice3:={x|radiusSq x=r^2 ∧ ∀ i,x∉W i}
theorem graph_sphere_domain (r:ℝ)(hr:0<r)(W:Fin 35→Set Slice3)(G:Fin 35→circleSet 1→ℝ)
    (wg:∀ t z s, longitudePoint r z s∈W t ↔ s=G t z)
    (np:∀ t,∀ x∈W t,0<(x 1)^2+(x 2)^2):
    sphereOffWalls W r = forward r '' Bands.complement G ∪ {pole r 1,pole r (-1)} :=by
  have wf (p:C×ℝ)(t:Fin 35):forward r p∈W t ↔ p.2=G t p.1:=by rw[forward_eq_longitude];exact wg t _ _
  have off(d:ℝ)(hd:d^2=1):pole r d∈sphereOffWalls W r:=
    ⟨pole_mem r d hd,fun t ht=>pole_not_punctured r d ⟨pole_mem r d hd,np t _ ht⟩⟩
  ext x;constructor
  · intro hx
    have hs:x∈sphere r:=hx.1
    rw[sphere_split r hr] at hs
    rcases hs with hp|hp
    · let e:=cylinderHomeomorph r hr
      let y:punctured r:=⟨x,hp⟩
      let q:=e.symm y
      have eq:forward r q=x:=congrArg Subtype.val (e.apply_symm_apply y)
      refine Or.inl ⟨q,fun i hh=>hx.2 i (eq ▸ (wf q i).mpr hh),eq⟩
    · exact Or.inr hp
  · intro h
    rcases h with ⟨p,hp,rfl⟩|e|e
    · exact ⟨(forward_mem r hr p).1,fun i hi=>hp i ((wf p i).mp hi)⟩
    · exact e ▸ off 1 (by norm_num)
    · exact e ▸ off (-1) (by norm_num)
#print axioms graph_sphere_domain
end
end Chapter10.WeakJacobian.Paper.Pert
