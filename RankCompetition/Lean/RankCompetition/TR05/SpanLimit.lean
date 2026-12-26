module

public import RankCompetition.TR05.MovingSpan

/-!
Spans obtained as limits along a punctured real neighbourhood.
Independence of a full set of limiting columns forces injectivity
at all sufficiently small nonzero parameters.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence


variable {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def attainable (L : ℝ → D →ₗ[ℝ] V) : Submodule ℝ V where
  carrier := { v | ∃ c : ℝ → V, Tendsto c (𝓝[≠] 0) (𝓝 v) ∧
    ∀ᶠ t in 𝓝[≠] (0:ℝ), c t ∈ (L t).range }
  zero_mem' := ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,h'⟩
    exact ⟨_,hx.add hy,(h.and h').mono fun _ hz => Submodule.add_mem _ hz.1 hz.2⟩
  smul_mem' := by
    rintro a b ⟨x,hx,h⟩
    exact ⟨_,hx.const_smul a,h.mono fun _ hz => Submodule.smul_mem _ a hz⟩

theorem steady {L : ℝ → D →ₗ[ℝ] V} {v : V} (hv : ∀ t, v ∈ (L t).range) :
    v ∈ attainable L := ⟨_,tendsto_const_nhds,Eventually.of_forall hv⟩

theorem via_limits [FiniteDimensional ℝ D] {H : D →ₗ[ℝ] V} {L : ℝ → D →ₗ[ℝ] V}
    (hi : Function.Injective H) (ha : ∀ w, H w ∈ attainable L) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Function.Injective (L t) := by
  let b := finBasis ℝ D
  have hs : ∀ i, ∃ c : ℝ → V, Tendsto c (𝓝[≠] 0) (𝓝 (H (b i))) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), c t ∈ (L t).range := fun i => ha (b i)
  choose c hc hr using hs
  have ht : Tendsto (fun t i => c i t) (𝓝[≠] 0) (𝓝 (H ∘ b)) :=
    tendsto_pi_nhds.mpr hc
  have hb := b.linearIndependent.map' H (LinearMap.ker_eq_bot.mpr hi)
  filter_upwards [ht.eventually hb.eventually,eventually_all.mpr hr] with t h h'
  let u (i) : (L t).range := ⟨c i t,h' i⟩
  have hu : LinearIndependent ℝ u := LinearIndependent.of_comp (L t).range.subtype h
  have he : finrank ℝ D ≤ finrank ℝ (L t).range := by
    simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank
  have := (L t).finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end RankCompetition.TR05.Confluence
