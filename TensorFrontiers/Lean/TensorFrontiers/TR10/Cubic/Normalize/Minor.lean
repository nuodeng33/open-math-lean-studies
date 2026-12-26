module

public import TensorFrontiers.TR10.Cubic.Normalize.Input

/-! Recovering an invertible minor from an intrinsic lower bound on flattening rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

section Selection

variable {σ E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

omit [DecidableEq κ] in
theorem independent_selection (g : σ → E)
    (h : Fintype.card κ ≤ finrank ℂ (Submodule.span ℂ (Set.range g))) :
    ∃ b : κ → σ, LinearIndependent ℂ (g ∘ b) := by
  obtain ⟨τ, a, _, he, hi⟩ := exists_linearIndependent' ℂ g
  have hf : Finite τ := hi.finite
  let _ := Fintype.ofFinite τ
  rw [← he, finrank_span_eq_card hi] at h
  let b : κ → τ := (Fintype.equivFin τ).symm ∘ Fin.castLE h ∘ Fintype.equivFin κ
  have hb : Function.Injective b :=
    (Fintype.equivFin τ).symm.injective.comp
      ((Fin.castLE_injective h).comp (Fintype.equivFin κ).injective)
  exact ⟨a ∘ b, hi.comp b hb⟩

end Selection

omit [DecidableEq κ] in
theorem dual_coords (f : (κ → ℂ) →ₗ[ℂ] ℂ) :
    ∃ u : κ → ℂ, ∀ v, f v = u ⬝ᵥ v := by
  refine ⟨fun j => f (Pi.single j 1), fun v => ?_⟩
  have he : ∑ j, v j • (Pi.single j 1 : κ → ℂ) = v := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hs := congrArg f he
  rw [map_sum] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

omit [DecidableEq κ] in
theorem full_columns (g : κ → ι → ι → ℂ) (hg : LinearIndependent ℂ g) :
    Submodule.span ℂ (Set.range fun x : ι × ι => fun j => g j x.1 x.2) = ⊤ := by
  by_contra hn
  obtain ⟨f, hf, he⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  obtain ⟨u, hu⟩ := dual_coords f
  have hz : ∑ j, u j • g j = 0 := by
    funext i k
    have hm : f (fun j => g j i k) = 0 :=
      he (Submodule.subset_span ⟨(i,k), rfl⟩)
    rw [hu] at hm
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, dotProduct] using hm
  have hu0 : u = 0 := funext (Fintype.linearIndependent_iff.mp hg _ hz)
  apply hf
  apply LinearMap.ext
  intro v
  rw [hu, hu0, zero_dotProduct]
  rfl

theorem minor_of_dimension [Fintype ι] (T : Cube ι)
    (h : Fintype.card κ ≤ finrank ℂ (Submodule.span ℂ (Set.range T))) :
    ∃ (row : κ → ι) (col : κ → ι × ι), (sample row col T).det ≠ 0 := by
  obtain ⟨row, hrow⟩ := independent_selection T h
  let g (x : ι × ι) : κ → ℂ := fun j => T (row j) x.1 x.2
  have hg : Submodule.span ℂ (Set.range g) = ⊤ := full_columns _ hrow
  have hh : Fintype.card κ ≤ finrank ℂ (Submodule.span ℂ (Set.range g)) := by
    rw [hg, finrank_top, finrank_pi]
  obtain ⟨col, hcol⟩ := independent_selection g hh
  refine ⟨row, col, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  have hs (u : κ → ℂ) : sample row col T *ᵥ u = ∑ j, u j • (g ∘ col) j := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      g, Function.comp_apply, sample, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  intro u v huv
  rw [hs, hs] at huv
  exact funext (Fintype.linearIndependent_iffₛ.mp hcol u v huv)

end TensorFrontiers.TR10.Cubic.Normalize
