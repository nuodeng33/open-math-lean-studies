module

public import RankCompetition.TR05.JetRecovery

/-!
Simultaneous interpolation in clusters of arbitrary finite sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group

theorem family_poly {I : Type} [Fintype I] {Y : I → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)] {X : Type}
    [AddCommGroup X] [Module ℝ X] {f : X → ∀ i, Y i}
    (h : ∀ i, PMap (fun x => f x i)) : PMap f := by
  have he : f = fun x => ∑ i, LinearMap.single ℝ Y i (f x i) := by
    funext x j
    simp [Finset.sum_apply]
  rw [he]
  exact PMap.sum _ (z := fun i x => LinearMap.single ℝ Y i (f x i))
    fun i _ => (PMap.linear _).comp (h i)

variable {I X D V : Type} [Fintype I] {b : I → ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Table (b : I → ℕ) (X : Type) := ∀ i, Fin (b i) → X

def grid (α : Table b ℝ) (p : Table b X × ℝ) : Table b X :=
  fun i => samples (α i) (p.1 i) p.2

theorem grid_poly (α : Table b ℝ) :
    PMap (grid (X := X) α) := by
  apply family_poly
  intro i
  apply family_poly
  intro j
  apply PMap.sum univ (z := fun k (p : Table b X × ℝ) =>
    (p.2 * α i j) ^ k.val • p.1 i k)
  intro k _
  exact PMap.smul ((PMap.snd.scalar.mul (IsPoly.const _)).pow _)
    ((PMap.proj k).comp ((PMap.linear (LinearMap.proj (R := ℝ) (φ := fun i => Fin (b i) → X) i)).comp PMap.fst))

omit [Fintype I] in
theorem grid_onto {α : Table b ℝ} (h : ∀ i, Function.Injective (α i)) :
    Function.Surjective fun x : Table b X => grid α (x,1) := by
  intro y
  exact ⟨fun i => recover (α i) (y i) 1,funext fun i => sample_recover (h i) _ one_ne_zero⟩

/-- Configurations obtained from independent jets, evaluated simultaneously
near their centers with arbitrary common analytic corrections per block. -/
theorem clustered [FiniteDimensional ℝ X] [FiniteDimensional ℝ D]
    (T : Table b X → D →ₗ[ℝ] V) (hp : ∀ v, PMap (fun y => T y v))
    {α : Table b ℝ} (h : ∀ i, Function.Injective (α i))
    {y : Table b X} (hy : Function.Injective (T y)) :
    General (fun x : Table b X => ∀ F : I → ℝ × ℝ → X,
      (∀ i, AnalyticAt ℝ (F i) 0) →
      (∀ i, ∀ᶠ z in 𝓝 (0:ℝ), F i (z,0) = value (x i) z) →
      ∀ᶠ s in 𝓝[≠] (0:ℝ),
        Function.Injective (T fun i j => F i (s * α i j,s))) := by
  refine (robust_minor T hp (grid_poly α) (grid_onto h) hy).mono ?_
  intro x hx F hf he
  let g : ℝ → Table b X := fun s i => recover (α i) (fun j => F i (s * α i j,s)) s
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => recover_limit (h i) _ (hf i) _ (he i)
  filter_upwards [hx g hg,self_mem_nhdsWithin] with s hs hu
  have hgrid : grid α (g s,s) = fun i j => F i (s * α i j,s) :=
    funext fun i => sample_recover (h i) _ (show s ≠ 0 from hu)
  rwa [hgrid] at hs

end RankCompetition.TR05.Jet
