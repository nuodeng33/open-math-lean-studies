module

public import RankCompetition.TR05.GrowthStationary

/-!
The vectors contained in a generic sum of subspaces form a linear
subspace. Every symmetry of the parametrization preserves it.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    {n : ℕ}
variable [FiniteDimensional ℝ X]

def common (T : X → D →ₗ[ℝ] V) (n : ℕ) : Submodule ℝ V where
  carrier := {v | General (fun x : Fin n → X => v ∈ (assemble T x).range)}
  zero_mem' := ⟨_,IsPoly.const 1,⟨0,one_ne_zero⟩,fun _ _ => Submodule.zero_mem _⟩
  add_mem' hv hw :=
    (General.and hv hw).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' c _ hv := General.mono hv fun _ h => Submodule.smul_mem _ c h

theorem stable {T : X → D →ₗ[ℝ] V} (f : X →ₗ[ℝ] X)
    (hf : Function.Involutive f) (g : V →ₗ[ℝ] V)
    (h : ∀ x z, g (T x z) ∈ (T (f x)).range)
    {v : V} (hv : v ∈ common T n) : g v ∈ common T n := by
  let A : (Fin n → X) →ₗ[ℝ] (Fin n → X) := LinearMap.pi fun i => f.comp (LinearMap.proj i)
  have ha : Function.Surjective A := fun x => ⟨A x,funext fun i => hf (x i)⟩
  change General (fun x : Fin n → X => v ∈ (assemble T x).range) at hv
  apply (hv.lift (PMap.linear A) ha).mono
  rintro x ⟨u,rfl⟩
  rw [assemble_apply,map_sum]
  refine Submodule.sum_mem _ ?_
  intro i _
  obtain ⟨y,hy⟩ := h (A x i) (u i)
  rw [← hy,show f (A x i) = x i from hf (x i)]
  exact block_mem ..

theorem common_small {Q : Type*} [Fintype Q] (T : X → D →ₗ[ℝ] (Q → ℝ))
    (h : ∀ x : Fin n → X, finrank ℝ (assemble T x).range < Fintype.card Q) :
    ¬ ∀ q : Q, Pi.single q (1:ℝ) ∈ common T n := by
  intro he
  change ∀ q : Q, General (fun x : Fin n → X => Pi.single q (1:ℝ) ∈ (assemble T x).range) at he
  have hh : General (fun x : Fin n → X =>
      ∀ q ∈ (univ : Finset Q), Pi.single q (1:ℝ) ∈ (assemble T x).range) :=
    General.all univ (P:=fun (q : Q) (x : Fin n → X) =>
      Pi.single q (1:ℝ) ∈ (assemble T x).range) fun q _ => he q
  obtain ⟨x,hx⟩ := hh.some
  have top : (assemble T x).range = ⊤ := by
    apply top_unique
    intro w _
    have ew : w = ∑ i, w i • Pi.single i (1:ℝ) := by
      ext k; simp [Finset.sum_apply,Pi.single_apply]
    rw [ew]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hx i hi)
  have := h x
  rw [top,finrank_top,finrank_pi] at this
  exact lt_irrefl _ this

end Growth
end RankCompetition.TR05.Group
