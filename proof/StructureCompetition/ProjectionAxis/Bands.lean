module

public import StructureCompetition.ProjectionAxis.Cover

/-! Ordered continuous semialgebraic walls and finite base tests for a bounded family. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry ProjectionBands Triangulation Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {I : Type} [Fintype I] {n : ℕ}

theorem base_semi {C : ℝ} (hc : 0 < C) :
    Semi (fun x : Base n => x ∈ Metric.closedBall (0:Base n) C) := by
  have h (i : Fin n) : Semi (fun x : Base n => -C ≤ x i ∧ x i ≤ C) :=
    ((IsPoly.const (-C)).le (PMap.proj i).scalar).and ((PMap.proj i).scalar.le (.const C))
  apply (Semi.all_finset (p := fun i (x : Base n) => -C ≤ x i ∧ x i ≤ C)
    Finset.univ (fun i _ => h i)).congr
  intro x
  simp only [Finset.mem_univ,forall_const,Metric.mem_closedBall,dist_zero_right,
    pi_norm_le_iff_of_nonneg hc.le,Real.norm_eq_abs,abs_le]

theorem bound_family (e : (Base n × ℝ) ≃L[ℝ] E) (A : I → Set E)
    (hb : ∀ i, Bornology.IsBounded (A i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x t, e (x,t) ∈ A i →
      x ∈ Metric.closedBall (0:Base n) C ∧ -C ≤ t ∧ t ≤ C := by
  have all : Bornology.IsBounded (⋃ i, A i) := Bornology.isBounded_iUnion.mpr hb
  have bound := e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image all
  obtain ⟨C,hc,sub⟩ := bound.subset_closedBall_lt 0 0
  refine ⟨C,hc,?_⟩
  intro i x t ht
  have h := sub (Set.mem_image_of_mem e.symm.toContinuousLinearMap (Set.mem_iUnion.mpr ⟨i,ht⟩))
  change e.symm (e (x,t)) ∈ _ at h
  rw [e.symm_apply_apply,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
    Real.norm_eq_abs,abs_le] at h
  rwa [Metric.mem_closedBall,dist_zero_right]

variable [FiniteDimensional ℝ E]

theorem bands (dim : Module.finrank ℝ E = n+1) (A : I → Set E)
    (hb : ∀ i, Bornology.IsBounded (A i)) (hs : ∀ i, Semi (fun x => x ∈ A i)) :
    ∃ (e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] E) (m : ℕ),
      Nonempty (Triangulation.Bands (fun i => e ⁻¹' A i) m) := by
  obtain ⟨S,dec⟩ := sign_family A hs
  obtain ⟨e,R,roots⟩ := axis_cover dim S
  obtain ⟨C,hc,hbound⟩ := bound_family e A hb
  let low : Slice (Base n) := Slice.poly (IsPoly.const (-C))
  let high : Slice (Base n) := Slice.poly (IsPoly.const C)
  let W := insert low (insert high R)
  have ne : W.Nonempty := ⟨low,Finset.mem_insert_self ..⟩
  obtain ⟨m,w,sorted,hit⟩ := sort_walls W ne
  have all : OnGaps (fun i => e ⁻¹' A i) w := by
    apply walls_gaps e dec sorted
    intro p hp nz x t ht
    obtain ⟨r,hr,eq⟩ := roots p hp nz x t ht
    obtain ⟨j,hj⟩ := hit x r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
    exact ⟨j,hj.trans eq⟩
  have pull (i : I) : Semi (fun z => z ∈ e ⁻¹' A i) :=
    (hs i).preimage (PMap.linear e.toLinearEquiv.toLinearMap)
  refine ⟨e,m,⟨{
    base := Metric.closedBall 0 C
    compact := isCompact_closedBall _ _
    definable := base_semi hc
    wall := fun j => (w j).val
    continuous := fun j => (w j).continuous
    graph := fun j => (w j).graph
    ordered := sorted
    cover := ?_
    tests := baseTests (fun i => e ⁻¹' A i) w
    test_semi := baseTests_semi pull
    equal := fun _ _ _ _ h => same_collision h
    decide := fun _ _ _ _ h _ _ lo hi _ _ below above => all.decide h lo hi below above
  }⟩⟩
  intro i x t ht
  obtain ⟨inBase,lo,hi⟩ := hbound i x t ht
  obtain ⟨j,hj⟩ := hit x low (Finset.mem_insert_self ..)
  obtain ⟨k,hk⟩ := hit x high (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  exact ⟨inBase,((sorted x (Fin.zero_le j)).trans_eq hj).trans lo,
    hi.trans (hk.symm.trans_le (sorted x (Fin.le_last k)))⟩

end
end StructureCompetition.ProjectionAxis
