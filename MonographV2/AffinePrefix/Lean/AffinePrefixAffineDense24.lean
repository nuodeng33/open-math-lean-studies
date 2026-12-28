import AffinePrefixPositiveExact24
import StructureCompetition.PrefixFamilies.Moved
import StructureCompetition.PrefixFamilies.Domain
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Set Filter Topology
open scoped Polynomial
noncomputable section
theorem positive_affine_dense24 {Θ : Set Parameters} (θ : Parameters) (hθ : θ∈Θ)
    (hd : 5*(depressedB θ)^2 < 8*(depressedA θ)^3) :
    domain 24 ⊆ closure (movedImage Θ univ 2 24) := by
  intro x hx
  let x0 : domain 24 := ⟨x,hx⟩
  let Y := normalizedTarget x0
  obtain ⟨hm,degree⟩ := normalized_spec x0 (by decide)
  obtain ⟨W,root⟩ := root_exists (s:=12) (by decide) hm (by simpa using degree)
  let Z := fun t : ℝ=>Y+C t*X^11
  let v := fun t : ℝ=>vector 24 (C (leading x0)*Z t)
  have v0 : v 0=x := by
    simp only [v,Z,map_zero,zero_mul,add_zero]
    exact recover_target x0
  have cv : Continuous v := by
    apply continuous_pi
    intro i
    simp only [v,vector,Z,coeff_C_mul,coeff_add,coeff_X_pow]
    fun_prop
  have den : Dense ({(W^2-Y).coeff 11}ᶜ : Set ℝ) := dense_compl_singleton _
  have hcl := mem_closure_image cv.continuousAt (den (0:ℝ))
  rw [v0] at hcl
  apply closure_mono _ hcl
  rintro _ ⟨t,ht,rfl⟩
  have dt : (C t*X^11).natDegree≤11 := (natDegree_C_mul_le ..).trans (natDegree_X_pow _).le
  have below : (C t*X^11).natDegree<Y.natDegree := by rw [degree];omega
  have mt : (Z t).Monic := hm.add_of_left (degree_lt_degree below)
  have dZ : (Z t).natDegree=24 := (natDegree_add_eq_left_of_natDegree_lt below).trans degree
  have rt : RootAtInfinity 12 (Z t) W := by
    refine ⟨root.monic,root.degree,?_⟩
    have eq : W^2-Z t=(W^2-Y)-C t*X^11 := by unfold Z;ring
    rw [eq]
    exact (natDegree_sub_le ..).trans_lt (max_lt root.error (dt.trans_lt (by decide)))
  have hR : (W^2-Z t).coeff 11≠0 := by
    have eq : W^2-Z t=(W^2-Y)-C t*X^11 := by unfold Z;ring
    rw [eq,coeff_sub,coeff_C_mul,coeff_X_pow_self,mul_one]
    exact sub_ne_zero.mpr (Ne.symm ht)
  obtain ⟨a,ha,q,V,p,hp⟩ := positive_discriminant_exact24 θ (Z t) W rt dZ mt hR hd
  let P := C (leading x0)*Z t
  have dP : P.natDegree=24 := (natDegree_C_mul (lead_ne x0)).trans dZ
  have nz : P≠0 := by intro z;rw [z,natDegree_zero] at dP;omega
  refine ⟨P,dP,nz,⟨a,mem_univ a,ha.ne',q+a*θ.u/4,θ,hθ,V,p,?_⟩,rfl⟩
  change (C (leading x0)*Z t).comp (C a*X+C (q+a*θ.u/4)) ∈ V
  rw [mul_comp,C_comp]
  exact mul_C_mem (leading x0) hp
#print axioms positive_affine_dense24
end
end StructureCompetition.PrefixFamilies
