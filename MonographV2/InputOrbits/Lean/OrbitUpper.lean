import OrbitUpperSpecial

/-! Full input orbits and arbitrary two-product continuations.
The polynomial relations persist on the closure of each exact-degree image. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace Upper
variable {V : Reg} {r h n m : ℕ} {P : ℝ[X] → Prop}

theorem affine_cover (hv : bounded V h) (one : (1:ℝ[X]) ∈ V)
    (cnt : basis_count V n) (hp : parametrized m P)
    (cut : 3*h < r)
    (means : ∀ M : ℝ[X], M.Monic → 2*M.natDegree = r → line V 1 M → P M)
    (size : m+n+(n+1)+1+2 ≤ r) : smallImage (attainable V 2 r) := by
  apply thin (((hp.squares cnt.2).readout cnt.1).affine) size
  rintro _ ⟨_,d,_,⟨p,hp',a,b,ha,rfl⟩,rfl⟩
  have dp : p.natDegree = r := (linearAffine_deg a b ha p).symm.trans d
  obtain ⟨l,M,N,K,hm,deg,run,hn,h₀,hk,e⟩ :=
    line.completed hv one hp' (by omega)
  exact ⟨_,⟨p,a,b,⟨l,M^2-N^2,K,⟨M,N,means M hm (deg.symm.trans dp) run,
    ⟨hn,h₀⟩,rfl⟩,hk,e⟩,rfl⟩,rfl⟩

theorem double_thin (hi : 34 < r) :
    smallImage (attainable spaceA 2 r ∪ attainable spaceB 2 r) := by
  have hw : (1:ℝ[X]) ∈ spaceA := basisA_mem 0
  have hv : (1:ℝ[X]) ∈ spaceB := basisB_mem 0
  exact (affine_cover boundA hw countA (monic_count (r/2)) (by omega)
    (fun M hm _ _ => ⟨hm,by omega⟩) (by omega)).union
    (affine_cover boundB hv countB (monic_count (r/2)) (by omega)
    (fun M hm _ _ => ⟨hm,by omega⟩) (by omega))

theorem special_thin : smallImage (attainable spaceA 2 34) := by
  have hw : (1:ℝ[X]) ∈ spaceA := basisA_mem 0
  exact affine_cover boundA hw countA special_count (by decide)
    (fun M hm _ h => first_17 h hm (by omega)) (by decide)

theorem high_S_thin (hi : 56 < r) : smallImage (attainable spaceS 2 r) := by
  have hw : (1:ℝ[X]) ∈ spaceS := by simpa [basisS,expS] using basisS_mem 0
  apply thin ((((monic_count (r/2)).squares countS.2).readout countS.1).translate)
    (by omega)
  rintro _ ⟨Y,d,_,run,rfl⟩
  obtain ⟨p,b,hp,rfl⟩ := reach_S run
  have dp : p.natDegree = r := by
    rwa [natDegree_comp,natDegree_add_C,natDegree_X,mul_one] at d
  obtain ⟨l,M,N,K,hm,deg,_,hn,h₀,hk,e⟩ :=
    line.completed boundS hw hp (by omega)
  exact ⟨_,⟨p,b,⟨l,M^2-N^2,K,⟨M,N,⟨hm,by omega⟩,⟨hn,h₀⟩,rfl⟩,
    hk,e⟩,rfl⟩,rfl⟩

lemma empty_of_thin {T : Set (VectorAt r)} (h : smallImage T) :
    interior (closure T) = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun nz => h.closure.no_open isOpen_interior nz interior_subset

#print axioms affine_cover
#print axioms double_thin
#print axioms special_thin
#print axioms high_S_thin
end Upper

theorem both_upper_two {r : ℕ} (hr : 34 < r) :
    interior (closure (attainable spaceA 2 r ∪ attainable spaceB 2 r)) = ∅ :=
  Upper.empty_of_thin (Upper.double_thin hr)

theorem single_upper_two {r : ℕ} (hr : 56 < r) :
    interior (closure (attainable spaceS 2 r)) = ∅ :=
  Upper.empty_of_thin (Upper.high_S_thin hr)

theorem A_34_nowhere :
    interior (closure (attainable spaceA 2 34)) = ∅ :=
  Upper.empty_of_thin Upper.special_thin

#print axioms both_upper_two
#print axioms single_upper_two
#print axioms A_34_nowhere

end
end MF25.FullOrbit
