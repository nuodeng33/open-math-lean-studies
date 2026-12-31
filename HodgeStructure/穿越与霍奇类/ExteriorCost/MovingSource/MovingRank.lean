import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace MovingSource

open Module Filter Topology

variable {E W : Type*} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem rank_line (f h : E →ₗ[ℂ] W) :
    ∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ f.range ≤ finrank ℂ (f+t • h).range := by
  let b := finBasis ℂ f.range
  have pick (i : Fin (finrank ℂ f.range)) : ∃ x, f x = (b i : W) := (b i).property
  choose v hv using pick
  have li : LinearIndependent ℂ (fun i => f (v i)) := by
    have hi : LinearIndependent ℂ (f.range.subtype ∘ b) :=
      b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
    simp_rw [hv]
    exact hi
  have c : Tendsto (fun t : ℂ => fun i => (f+t • h) (v i)) (𝓝 0)
      (𝓝 (fun i => f (v i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have cont : Continuous (fun t : ℂ => f (v i) + t • h (v i)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using cont.tendsto 0
  filter_upwards [c.eventually li.eventually] with t ht
  let g := f+t • h
  have hil : LinearIndependent ℂ (g.rangeRestrict ∘ v) :=
    LinearIndependent.of_comp g.range.subtype ht
  simpa using hil.fintype_card_le_finrank

theorem rank_jump (f h : E →ₗ[ℂ] W) {x : E} (hx : f x=0)
    (hh : h x ∉ f.range) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), finrank ℂ f.range < finrank ℂ (f+t • h).range := by
  let g := f.coprod (LinearMap.toSpanSingleton ℂ W (h x))
  let k := h.coprod (0 : ℂ →ₗ[ℂ] W)
  have hlt : f.range < g.range := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨v,rfl⟩
      exact ⟨(v,0),by simp [g]⟩
    · intro hle
      apply hh
      exact hle (show h x ∈ g.range from ⟨(0,1),by simp [g]⟩)
  filter_upwards [(rank_line g k).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht hn
  have nz : t ≠ 0 := hn
  have sub : (g+t • k).range ≤ (f+t • h).range := by
    rintro _ ⟨⟨v,a⟩,rfl⟩
    refine ⟨v+(a/t) • x,?_⟩
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hx,smul_zero,
      add_zero,g,k,LinearMap.coprod_apply,LinearMap.toSpanSingleton_apply,
      LinearMap.zero_apply,smul_add,smul_smul]
    rw [div_mul_cancel₀ _ nz,zero_add,add_right_comm]
  exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_le (ht.trans (Submodule.finrank_mono sub))

end MovingSource
