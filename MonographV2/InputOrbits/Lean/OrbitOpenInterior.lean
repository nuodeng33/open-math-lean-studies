import OrbitOpenResidue

/-! Intersect an open image with the locus of the exact target degree. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 800000

theorem interior_of_cover {r j : ℕ} {V : Reg} {f : VectorAt r → ℝ[X]} {U : Set (VectorAt r)}
    (hd : ∀ x, (f x).natDegree ≤ r) (hu : ∀ x ∈ U, reach V j (f x))
    (h : ∀ᶠ y in 𝓝 (vector r (f 0)), ∃ x ∈ U, vector r (f x) = y) :
    (interior (attainable V j r)).Nonempty := by
  let v := vector r (f 0)
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp h
  let i : Fin (r+1) := Fin.last r
  have openSet : IsOpen (W ∩ {y : VectorAt r | y i ≠ 0}) :=
    op.inter (isOpen_ne_fun (continuous_apply _) continuous_const)
  have small : W ∩ {y : VectorAt r | y i ≠ 0} ⊆ attainable V j r := by
    rintro y ⟨hy,nz⟩
    obtain ⟨x,hx,rfl⟩ := sub hy
    change (f x).coeff r ≠ 0 at nz
    exact ⟨f x,le_antisymm (hd x) (le_natDegree_of_ne_zero nz),
      fun e => nz (by rw [e,coeff_zero]),hu x hx,rfl⟩
  have inside := interior_maximal small openSet
  by_cases hz : v i = 0
  · let arc : ℝ → VectorAt r := fun t k => v k + t
    have hc : Continuous arc := by unfold arc; fun_prop
    have e : arc 0 = v := by ext k; simp [arc]
    have hh := (hc.tendsto 0).eventually (op.eventually_mem (show arc 0 ∈ W from e.symm ▸ mem))
    obtain ⟨t,ht,pt⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t)).exists
    exact ⟨arc t,inside ⟨ht,by change v i+t≠0;rw [hz,zero_add];exact pt.ne'⟩⟩
  exact ⟨v,inside ⟨mem,hz⟩⟩

#print axioms interior_of_cover
end
end MF25.FullOrbit
