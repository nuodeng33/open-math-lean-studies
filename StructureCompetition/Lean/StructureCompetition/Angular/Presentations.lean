module

public import StructureCompetition.Angular.AngularCriterion
public import StructureCompetition.SemiGeometry.Minima

/-! The planar polynomials give semialgebraic computations, so the angular criterion applies to the actual presentation minima. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open RealProjection SemiGeometry Metric

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Planar.polynomial (h : Planar d f) : PMap f := by
  obtain ⟨p,_,rfl⟩ := h
  have hr : IsPoly (fun z : ℂ => z.re) := IsPoly.linear Complex.reLm
  have hi : IsPoly (fun z : ℂ => z.im) := IsPoly.linear Complex.imLm
  have hh : evaluate d p=fun z => ∑ i∈Finset.range (d+1),
      (z.re^(d-i)*z.im^i) • p.coeff i := by
    funext z
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
    ring
  rw [hh]
  exact PMap.sum _ (z := fun i (z : ℂ) => (z.re^(d-i)*z.im^i) • p.coeff i)
    (fun i _ => PMap.smul ((hr.pow _).mul (hi.pow i)) (.const _))

theorem polynomial_id_diagram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : V → E} (hg : PMap g) :
    Semi (fun z => z∈Diagram id g) := by
  refine (semi_eq (hg.comp PMap.snd) PMap.fst).congr ?_
  rintro ⟨y,x⟩
  constructor
  · exact fun h => ⟨x,Prod.ext h rfl⟩
  rintro ⟨u,hu⟩
  obtain ⟨rfl,rfl⟩ := (show g u=y ∧ u=x from Prod.mk.inj hu)
  rfl

theorem Planar.target_graph (h : Planar d f) (e : ℂ ≃L[ℝ] E) :
    Semi (fun z => z∈Diagram id (e ∘ f)) :=
  polynomial_id_diagram ((PMap.linear e.toLinearEquiv.toLinearMap).comp h.polynomial)

theorem Planar.least (h : Planar d f) (e : ℂ ≃L[ℝ] E) {K : Set E}
    (hk : IsCompact K) (hn : K.Nonempty) {j : ℕ} (hj : 1≤j) :
    IsLeast (robustCosts id (e ∘ f) K j) (W_M (e ∘ f) K j) ∧
      IsLeast (stableCosts id (e ∘ f) K j) (W_M (e ∘ f) K j) :=
  least_errors IsEmbedding.id (e.continuous.comp h.continuous) (h.target_graph e) hk hn hj

theorem MapData.presentations (h : MapData d f φ ν) (e : ℂ ≃L[ℝ] E)
    {K : Set E} (hk : IsCompact K) (hr : MeetsRays e.toHomeomorph K) :
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → ℂ), Presents id q →
      W_inf_R ((e ∘ f) ∘ q) K < W_R ((e ∘ f) ∘ q) K 1) ↔ AtThreshold φ ν ∧ ShortPieces φ := by
  obtain ⟨r,_,hr'⟩ := hr 0
  have hn : K.Nonempty := ⟨_,hr'⟩
  rw [strict_iff IsEmbedding.id (e.continuous.comp h.form.continuous) (h.form.target_graph e)
    hk hn le_rfl,onto_target (e.surjective.comp h.onto) hn]
  exact h.criterion e.toHomeomorph hk hr

end
end StructureCompetition.Angular
