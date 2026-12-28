module

public import StructureCompetition.ProjectionAxis.Direction

/-! A single linear axis for a finite family, preserving every polynomial including its zero branch. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {n : ℕ}

theorem common_axis (dim : Module.finrank ℝ E = n+1) (S : Finset (PolyRing E)) :
    ∃ e : (Base n × ℝ) ≃L[ℝ] E, ∀ p ∈ S,
      (∀ z, p.val (e z) = 0) ∨
      ∃ (q : Param (Base n)) (d : ℕ) (c : ℝ), c ≠ 0 ∧
        (∀ x, (q.map (point x)).natDegree = d ∧ (q.map (point x)).leadingCoeff = c) ∧
        ∀ x t, value (point x) t q = p.val (e (x,t)) := by
  obtain ⟨e,v,axisEq,heads⟩ := axis n dim S
  refine ⟨e,?_⟩
  intro p hp
  by_cases hz : p = 0
  · subst p
    exact Or.inl fun _ => rfl
  obtain ⟨q,hq⟩ := split_polynomial (IsPoly.comp (f:=p.val) p.property
    (PMap.linear e.toLinearEquiv.toLinearMap))
  have hc := heads p hp hz
  refine Or.inr ⟨q,(radial p).natDegree,_,hc,?_,hq⟩
  intro x
  apply degree_of_limit _ _ hc
  apply (asymptotic p v (e (x,0))).congr'
  filter_upwards with t
  have he : value (point x) t q = p.val (e (x,t)) := hq x t
  rw [axisEq] at he
  exact congrArg (· / t^(radial p).natDegree) he.symm

theorem common_uniform (dim : Module.finrank ℝ E = n+1) (S : Finset (PolyRing E)) :
    ∃ e : (Base n × ℝ) ≃L[ℝ] E, ∀ p ∈ S,
      (∀ z, p.val (e z) = 0) ∨
      (IsPoly (fun z => p.val (e z)) ∧ ∃ (k : ℕ) (c : ℝ), c ≠ 0 ∧
        ∀ x : Base n, ∃ q : ℝ[X], q.natDegree = k ∧ q.leadingCoeff = c ∧
          ∀ t, q.eval t = p.val (e (x,t))) := by
  obtain ⟨e,he⟩ := common_axis dim S
  refine ⟨e,?_⟩
  intro p hp
  rcases he p hp with hz|⟨q,k,c,nz,spec,eq⟩
  · exact .inl hz
  exact .inr ⟨IsPoly.comp (f := p.val) p.property (PMap.linear e.toLinearEquiv.toLinearMap),
    k,c,nz,fun x => ⟨_,(spec x).1,(spec x).2,eq x⟩⟩

end
end StructureCompetition.ProjectionAxis
