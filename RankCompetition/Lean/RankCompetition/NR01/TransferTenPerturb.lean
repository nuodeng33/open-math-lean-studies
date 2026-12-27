module

public import RankCompetition.NR01.TransferTenFrame

/-! Translate the nine-coordinate slice while preserving
all strict comparisons in a fixed affine cut. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

open Filter Topology

def Agrees (U : Submodule ℝ V9) (d c : V9) (f : V9 →ₗ[ℝ] ℝ) (h : ℝ) : Prop :=
  ∀ S, ∀ hS : BasisSet U S, (h < f (solve hS d) → h < f (solve hS c)) ∧
    (f (solve hS d) < h → f (solve hS c) < h)

lemma translate (U : Submodule ℝ V9) (d : V9) (f : V9 →ₗ[ℝ] ℝ) (h : ℝ) :
    ∃ c, Generic U c ∧ Preserves U d c ∧ Agrees U d c f h := by
  have hp : ∀ᶠ c in 𝓝 d, Preserves U d c := by
    unfold Preserves
    rw [eventually_all]
    intro S
    rw [eventually_all]
    intro hS
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun y => solve hS y i) d :=
      ((continuous_apply i).comp (solve hS).continuous_of_finiteDimensional).continuousAt
    apply Filter.Eventually.and
    · rw [eventually_all]
      exact fun h' => continuousAt_const.eventually_lt hc h'
    rw [eventually_all]
    exact fun h' => hc.eventually_lt continuousAt_const h'
  have hq : ∀ᶠ c in 𝓝 d, Agrees U d c f h := by
    unfold Agrees
    rw [eventually_all]
    intro S
    rw [eventually_all]
    intro hS
    have hc : ContinuousAt (fun y => f (solve hS y)) d :=
      (f.continuous_of_finiteDimensional.comp (solve hS).continuous_of_finiteDimensional).continuousAt
    apply Filter.Eventually.and
    · rw [eventually_all]
      exact fun h' => continuousAt_const.eventually_lt hc h'
    rw [eventually_all]
    exact fun h' => hc.eventually_lt continuousAt_const h'
  exact (generic_dense U).inter_nhds_nonempty (hp.and hq)

variable {U : Submodule ℝ V9} {d c : V9} {f : V9 →ₗ[ℝ] ℝ} {h : ℝ}

lemma Agrees.keep (ha : Agrees U d c f h) (hp : Preserves U d c)
    {y : V9} (hy : Feasible U d y) (hf : h < f y) (hs : BasisSet U (active y)) :
    ∃ z : Points U c, active z.val = active y ∧ h < f z.val := by
  let z := solve hs c
  obtain ⟨hm,hsub⟩ := solve_spec hs c
  have he : solve hs d = y := solve_eq hs hy.1 (Subset.refl _)
  have hpos (i) (hi : i ∉ active y) : 0 < z i := by
    apply (hp _ hs i).1
    rw [he]
    exact (hy.2 i).lt_of_ne (fun h' => hi (mem_active.mpr h'.symm))
  have hz : Vertex U c z := by
    refine ⟨⟨hm,fun i => ?_⟩,fun v hv h' => (determines_of_inj hs.1) _ hv
      (fun i hi => h' i (hsub hi))⟩
    by_cases hi : i ∈ active y
    · exact (mem_active.mp (hsub hi)).ge
    exact (hpos i hi).le
  refine ⟨⟨z,hz⟩,Subset.antisymm ?_ hsub,(ha _ hs).1 (by rw [he];exact hf)⟩
  intro i hi
  by_contra hh
  exact (hpos i hh).ne' (mem_active.mp hi)

lemma Agrees.back (ha : Agrees U d c f h) (hp : Preserves U d c) (hc : Generic U c)
    (z : Points U c) (hz : h < f z.val) : ∃ y, Feasible U d y ∧ active z.val ⊆ active y ∧ h ≤ f y := by
  let hs := hc.basis z.property
  have he := solve_eq hs z.property.1.1 (Subset.refl _)
  obtain ⟨hm,hsub⟩ := solve_spec hs d
  refine ⟨_,⟨hm,fun i => ?_⟩,hsub,?_⟩
  · by_contra! hi
    have hlt := (hp _ hs i).2 hi
    rw [he] at hlt
    exact hlt.not_ge (z.property.1.2 i)
  by_contra! hi
  have hlt := (ha _ hs).2 hi
  rw [he] at hlt
  exact hlt.not_ge hz.le

end RankCompetition.NR01.Odd.Ten.CapGeometry
