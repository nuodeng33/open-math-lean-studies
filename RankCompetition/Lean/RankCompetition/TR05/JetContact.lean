module

public import RankCompetition.TR05.JetCluster

/-!
A common tangent space for the split points must contain the full ordinary frame.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group

variable {I X D V : Type} [Fintype I] {b : I → ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def frame (b : I → ℕ) (A : X → D →ₗ[ℝ] V)
    (x : Table b X) : Table b D →ₗ[ℝ] V where
  toFun v := ∑ i, ∑ j, A (x i j) (v i j)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] in
theorem frame_poly {A : X → D →ₗ[ℝ] V} (hp : ∀ u, PMap (fun x => A x u)) (v : Table b D) :
    PMap (fun x => frame b A x v) := by
  refine PMap.sum univ (z := fun i (x : Table b X) => ∑ j, A (x i j) (v i j)) ?_
  intro i _
  refine PMap.sum univ (z := fun j (x : Table b X) => A (x i j) (v i j)) ?_
  intro j _
  exact (hp _).comp ((PMap.proj j).comp (PMap.linear
    (LinearMap.proj (R := ℝ) (φ := fun i => Fin (b i) → X) i)))

/-- A fixed space holding the ordinary tangents of every analytic split has
room for the whole collection of independent ordinary columns. -/
theorem contact_bound (A : X → D →ₗ[ℝ] V) (hp : ∀ u, PMap (fun x => A x u))
    {α : Table b ℝ} (h : ∀ i, Function.Injective (α i))
    {y : Table b X} (hy : Function.Injective (frame b A y)) :
    General (fun x : Table b X => ∀ (F : I → ℝ × ℝ → X) (M : Submodule ℝ V),
      (∀ i, AnalyticAt ℝ (F i) 0) →
      (∀ i, ∀ᶠ z in 𝓝 (0:ℝ), F i (z,0) = value (x i) z) →
      (∀ i j, ∀ᶠ s in 𝓝[≠] (0:ℝ), (A (F i (s * α i j,s))).range ≤ M) →
      ∃ U : Table b D →ₗ[ℝ] V, Function.Injective U ∧ U.range ≤ M) := by
  refine (clustered (frame b A) (frame_poly hp) h hy).mono ?_
  intro x hx F M hf he hm
  have ht : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ i j, (A (F i (s * α i j,s))).range ≤ M :=
    eventually_all.mpr fun i => eventually_all.mpr (hm i)
  obtain ⟨s,hs,ht'⟩ := ((hx _ hf he).and ht).exists
  refine ⟨_,hs,?_⟩
  rintro _ ⟨v,rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    ht' i j (LinearMap.mem_range_self _ (v i j))

theorem contact_dimension [FiniteDimensional ℝ V]
    (A : X → D →ₗ[ℝ] V) (hp : ∀ u, PMap (fun x => A x u))
    {α : Table b ℝ} (h : ∀ i, Function.Injective (α i))
    {y : Table b X} (hy : Function.Injective (frame b A y)) :
    General (fun x : Table b X => ∀ (F : I → ℝ × ℝ → X) (M : Submodule ℝ V),
      (∀ i, AnalyticAt ℝ (F i) 0) →
      (∀ i, ∀ᶠ z in 𝓝 (0:ℝ), F i (z,0) = value (x i) z) →
      (∀ i j, ∀ᶠ s in 𝓝[≠] (0:ℝ), (A (F i (s * α i j,s))).range ≤ M) →
      (∑ i, b i) * finrank ℝ D ≤ finrank ℝ M) := by
  refine (contact_bound A hp h hy).mono ?_
  intro x hx F M hf he hm
  obtain ⟨U,hU,hM⟩ := hx F M hf he hm
  have hd := Submodule.finrank_mono hM
  rw [LinearMap.finrank_range_of_inj hU] at hd
  simpa [Table,finrank_pi_fintype,Finset.sum_mul] using hd

end RankCompetition.TR05.Jet
