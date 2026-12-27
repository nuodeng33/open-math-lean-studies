module

public import StructureCompetition.PencilSelection.TrialPair

/-!
# The trial rule gives an actual seventh multiplication

PAIR-OBSTRUCTION.md §5. Every ordinary output has degree exactly
forty-four in the ordinary polynomial ring. The old terminal term
lies in the very same readout space as the two factors.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {f g z : ℝ[X]} {a : ℝ}

theorem OrdinaryPair.prefix_bound (h : OrdinaryPair f g) (hs : StandardPair f g)
    (hc : f.coeff 23 = 0) : bounded (recoveredSpace f g) 12 := by
  obtain ⟨V,A,hf,hg,ht,hd⟩ := h
  rw [A.recovery ht hd hf hg hs hc]
  exact bounded_mono A.prefixData.T.bound ht.le

theorem StandardPair.product_degree (hs : StandardPair f g) (ha : a ≠ 0)
    (hz : z.natDegree ≤ 12) : (C a*(f*g)+z).natDegree = 44 := by
  have hd : (C a*(f*g)).natDegree = 44 := by
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha),
      hs.first.natDegree_mul hs.second,hs.deg1,hs.deg2]
  exact (natDegree_add_eq_left_of_natDegree_lt (hz.trans_lt (by omega))).trans hd

theorem OrdinaryOutput.actual (h : OrdinaryOutput f) :
    f.natDegree = 44 ∧ ∃ V, Program initial 7 V ∧ f ∈ V := by
  obtain ⟨p,q,z,a,t,hs,hc,ho,hz,ha,rfl⟩ := h
  refine ⟨(natDegree_taylor ..).trans (hs.product_degree ha
    (ho.prefix_bound hs hc _ hz)),?_⟩
  obtain ⟨V,hV,hv,hp,hq⟩ := ho.joint hs hc
  have hm : C a*(p*q)+z ∈ augment V (p*q) :=
    (augment V (p*q)).add_mem (mul_C_mem a (new_mem _ _)) (old_mem (hv hz))
  exact ⟨_,(hV.gate hp hq).translate t,Submodule.mem_map_of_mem hm⟩

theorem ordinary_actual : ordinaryImage ⊆ allSevenImage := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.actual.1,hp.actual.2,rfl⟩

theorem OrdinaryOutput.scale (h : OrdinaryOutput f) (ha : a ≠ 0) :
    OrdinaryOutput (C a*f) := by
  obtain ⟨p,q,z,b,t,hs,hc,ho,hz,hb,rfl⟩ := h
  refine ⟨p,q,C a*z,a*b,t,hs,hc,ho,mul_C_mem a hz,mul_ne_zero ha hb,?_⟩
  rw [map_mul,mul_assoc,← mul_add,taylor_mul,taylor_C]

theorem RawPencil.old_bound (Q : RawPencil) : bounded Q.old 12 := by
  rintro z ⟨p,hp,rfl⟩
  exact (natDegree_taylor ..).trans_le (bounded_V Q.P p hp)

theorem RawPencil.trial (Q : RawPencil) (hz : z ∈ Q.old) :
    trialProduct Q.f Q.g + trialRetraction Q.f Q.g z = Q.f*Q.g+z := by
  rw [Q.readout hz,trialProduct,Q.erase]

end
end StructureCompetition.PencilSelection
