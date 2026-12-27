module

public import RankCompetition.NR01.TransferTenFamilies

/-! A small objective perturbation separates the two families
and is nonconstant on every edge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

open Filter Topology

namespace Deletion
variable (R : Deletion W b a)

theorem order {D : Points R.U R.c → Fin 9 → V9} (hD : Directions D) :
    ∃ f : V9 →ₗ[ℝ] ℝ, Good D f ∧
      ∀ x ∈ R.minus, ∀ y ∉ R.minus, f y.val < f x.val := by
  obtain ⟨g,hg⟩ := hD.objective
  let l (t : ℝ) := t • g - R.f
  have eval (x : V9) (t : ℝ) : l t x = t * g x - R.f x := rfl
  have cont (x : V9) : ContinuousAt (fun t : ℝ => l t x) 0 := by
    simp only [eval]
    fun_prop
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), Good D (l t) := by
    unfold Good
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro hi
    by_cases h : R.f (D x i) = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [eval,h,sub_zero]
      exact mul_ne_zero (show 0 < t from ht).ne' (hg x _ hi)
    exact ((cont (D x i)).eventually_ne (show l 0 (D x i) ≠ 0 by simp [eval,h])).filter_mono
      nhdsWithin_le_nhds
  have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ R.minus, ∀ y ∉ R.minus, l t y.val < l t x.val := by
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro hx
    rw [eventually_all]
    intro y
    rw [eventually_all]
    intro hy
    have he := lt_of_le_of_lt (mem_filter.mp hx).2 ((R.not_minus).mp hy)
    exact ((cont y.val).eventually_lt (cont x.val) (by simp [eval,he])).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,he⟩ := (hp.and hq).exists
  exact ⟨l t,ht,he⟩

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
