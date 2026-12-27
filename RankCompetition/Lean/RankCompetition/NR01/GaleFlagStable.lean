module

public import RankCompetition.NR01.GaleFlagShear

/-!
# Stability of already surjective coordinate maps
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

def Onto (V : Submodule ℝ E) (A : E ≃ₗ[ℝ] E) (S : Finset (Fin 9)) :=
  ∀ y : E, ∃ x ∈ V, ∀ i ∈ S, A x i = y i

theorem Onto.surj (h : Onto V A S) :
    Function.Surjective (Slice.restr (V.map A.toLinearMap) S) := by
  intro z
  obtain ⟨y,rfl⟩ := Slice.evalOn_surjective S z
  obtain ⟨x,hx,he⟩ := h y
  exact ⟨⟨A x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩,funext fun i => he _ i.property⟩

theorem Onto.basis (h : Onto V A S) (hd : finrank ℝ V = S.card) :
    Slice.BasisSet (V.map A.toLinearMap) S := by
  have he : finrank ℝ (V.map A.toLinearMap) = finrank ℝ (S → ℝ) := by
    rw [← (A.submoduleMap V).finrank_eq,hd,finrank_pi,Fintype.card_coe]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h.surj,h.surj⟩

theorem Onto.stable (h : Onto V A S) (i j : Fin 9) (hne : i ≠ j) :
    ∀ᶠ t : ℝ in 𝓝 0, Onto V (A.trans (shear i j hne t)) S := by
  obtain ⟨u,hu,hU⟩ := h (Pi.single i 1)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 1 + t * A u j ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => 1 + t * A u j) 0 := by fun_prop
    exact hc.eventually_ne (by simp)
  filter_upwards [hn] with t ht
  intro y
  obtain ⟨x,hx,hX⟩ := h y
  let r := t*A x j / (1 + t*A u j)
  refine ⟨x - r • u,V.sub_mem hx (V.smul_mem r hu),?_⟩
  intro k hk
  change shear i j hne t (A (x-r • u)) k = y k
  rw [map_sub,map_smul]
  by_cases e : k=i
  · subst k
    rw [shear_same,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,hX _ hk,hU _ hk,Pi.single_eq_same]
    have hr : r*(1+t*A u j) = t*A x j := div_mul_cancel₀ _ ht
    linear_combination -hr
  rw [shear_other hne _ _ e,Pi.sub_apply,Pi.smul_apply,hX _ hk,hU _ hk,
    Pi.single_eq_of_ne e,smul_zero,sub_zero]


end RankCompetition.NR01.Gale.Flag
