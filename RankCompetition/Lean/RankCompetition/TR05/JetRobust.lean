module

public import RankCompetition.TR05.FirstTerm

/-!
A generic polynomial minor survives arbitrary errors of higher weighted order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group

variable {X D V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ D]

/-- Full rank persists along every moving input converging to a generic
initial value, even if the parametrization collapses at zero. -/
theorem robust_minor (T : V → D →ₗ[ℝ] W) (hp : ∀ v, PMap (fun y => T y v))
    {c : X × ℝ → V} (hc : PMap c) (hsur : Function.Surjective fun x => c (x,1))
    {y : V} (hy : Function.Injective (T y)) :
    General (fun x : X =>
      ∀ g : ℝ → X, Tendsto g (𝓝[≠] 0) (𝓝 x) →
        ∀ᶠ s in 𝓝[≠] (0:ℝ), Function.Injective (T (c (g s,s)))) := by
  obtain ⟨f,hf,⟨a,ha⟩,hi⟩ := general_injective T hp hy
  let u (x : X) := (x,(0:ℝ))
  have hu : PMap u := PMap.id.prod (PMap.const _)
  have h₁ : ∃ x, f (c (u x + ((0:X),(1:ℝ)))) ≠ 0 := by
    obtain ⟨x,rfl⟩ := hsur a
    exact ⟨x,by simpa [u] using ha⟩
  refine (Confluence.persistent (hf.comp hc) hu (PMap.const _) h₁).mono ?_
  intro x hx g hg
  filter_upwards [hx g hg] with s hs
  apply hi
  simpa [u] using hs

end RankCompetition.TR05.Jet
