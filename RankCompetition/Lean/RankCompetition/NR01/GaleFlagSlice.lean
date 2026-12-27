module

public import RankCompetition.NR01.GaleFlag

/-!
# The normalized coordinate slice of a general six-dimensional subspace
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

def tangent (V : Submodule ℝ E) (u : E) := V ⊓ (Slice.weight u).ker

def Anchor (V : Submodule ℝ E) (u b : E) : Prop :=
  b ∈ V ∧ (∀ i, 0 < b i) ∧ (∀ i, 0 < u i) ∧ Slice.weight u b = 1

theorem Anchor.normalized (h : Anchor V u b) (x : E) :
    x - b ∈ tangent V u ↔ x ∈ V ∧ weight u x = 1 := by
  rw [tangent,Submodule.mem_inf,V.sub_mem_iff_left h.1,LinearMap.mem_ker,
    map_sub,h.2.2.2,sub_eq_zero]

theorem Anchor.feasible (h : Anchor V u b) (x : E) :
    Feasible (tangent V u) b x ↔ x ∈ V ∧ (∀ i, 0 ≤ x i) ∧ weight u x = 1 := by
  rw [Feasible,h.normalized]
  tauto

theorem Anchor.no_ray (h : Anchor V u b) : NoRay (tangent V u) := by
  intro x hx hp
  have he : weight u x = 0 := hx.2
  rw [weight_apply] at he
  funext i
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (h.2.2.1 k).le (hp k))).mp he i (mem_univ _))).resolve_left
      (h.2.2.1 i).ne'

theorem Anchor.dim (h : Anchor V u b) (hd : finrank ℝ V = 6) :
    finrank ℝ (tangent V u) = 5 := by
  let f := (weight u).comp V.subtype
  have hs : Function.Surjective f := by
    intro t
    refine ⟨⟨t • b,V.smul_mem _ h.1⟩,?_⟩
    change weight u (t • b) = t
    rw [map_smul,h.2.2.2,smul_eq_mul,mul_one]
  have hk : f.ker.map V.subtype = tangent V u := by
    ext z
    rw [Submodule.mem_map,tangent,Submodule.mem_inf]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    rintro ⟨hz,he⟩
    exact ⟨⟨z,hz⟩,he,rfl⟩
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,hd,
    show finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 by simp] at he
  rw [← hk,Submodule.finrank_map_subtype_eq]
  omega


end RankCompetition.NR01.Gale.Flag
