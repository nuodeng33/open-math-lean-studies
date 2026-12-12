import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRight

namespace MF25.ACFlagSigns

open Filter Topology

/-- An odd leading power realizes either prescribed sign while respecting
any additional condition valid throughout a punctured neighborhood. -/
theorem odd_unit_sign {f a : ℝ → ℝ} {m : ℕ} (hm : Odd m)
    (hfa : ∀ᶠ x in 𝓝[≠] (0 : ℝ), f x = x^m * a x)
    (ha : ContinuousAt a 0) (ha₀ : a 0 ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[≠] (0 : ℝ), P x) :
    ∃ x : ℝ, x ≠ 0 ∧ P x ∧ 0 < σ * f x := by
  have hc : ContinuousAt (fun x => σ * a x) 0 := continuousAt_const.mul ha
  have he := hp.and hfa
  rcases lt_or_gt_of_ne (mul_ne_zero hσ ha₀) with hn | hn
  · have ht : ∀ᶠ x in 𝓝 (0 : ℝ), σ * a x < 0 := hc.tendsto.eventually_lt_const hn
    have hl : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0 := self_mem_nhdsWithin
    obtain ⟨x, hx, hxσ, hpx, hfx⟩ := (hl.and ((ht.filter_mono nhdsWithin_le_nhds).and
      (he.filter_mono (nhdsLT_le_nhdsNE 0)))).exists
    refine ⟨x, hx.ne, hpx, ?_⟩
    rw [hfx, mul_left_comm]
    exact mul_pos_of_neg_of_neg (hm.pow_neg hx) hxσ
  · have ht : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < σ * a x := hc.tendsto.eventually_const_lt hn
    have hr : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨x, hx, hxσ, hpx, hfx⟩ := (hr.and ((ht.filter_mono nhdsWithin_le_nhds).and
      (he.filter_mono (nhdsGT_le_nhdsNE 0)))).exists
    refine ⟨x, hx.ne', hpx, ?_⟩
    rw [hfx, mul_left_comm]
    exact mul_pos (pow_pos hx _) hxσ

/-- First choose u on the axis and then v on its vertical fiber.
The punctured neighborhood for the second expansion may depend on u. -/
theorem flag_signs {A C c : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {m n : ℕ}
    (hm : Odd m) (hn : Odd n)
    (ha : ContinuousAt a 0) (ha₀ : a 0 ≠ 0)
    (haxis : ∀ᶠ u in 𝓝[≠] (0 : ℝ), A u 0 = u^m * a u)
    (hfiber : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ContinuousAt (A u) 0 ∧
      ContinuousAt (c u) 0 ∧ c u 0 ≠ 0 ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℝ), C u v = v^n * c u v)
    {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 ((0 : ℝ), (0 : ℝ))) :
    ∃ u v : ℝ, (u, v) ∈ N ∧ u ≠ 0 ∧ v ≠ 0 ∧ 0 < σ * A u v ∧ 0 < τ * C u v := by
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hN
  have hu : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ U := nhdsWithin_le_nhds hU
  obtain ⟨u, hnu, ⟨huU, hA, hc, hc₀, hC⟩, hpos⟩ :=
    odd_unit_sign (f := fun u => A u 0) hm haxis ha ha₀ hσ (hu.and hfiber)
  have hcont : ContinuousAt (fun v => σ * A u v) 0 := continuousAt_const.mul hA
  have hv : ∀ᶠ v in 𝓝 (0 : ℝ), v ∈ V ∧ 0 < σ * A u v :=
    (show ∀ᶠ v in 𝓝 (0 : ℝ), v ∈ V from hV).and (hcont.tendsto.eventually_const_lt hpos)
  obtain ⟨v, hnv, ⟨hvV, hp⟩, hq⟩ :=
    odd_unit_sign hn hC hc hc₀ hτ (hv.filter_mono nhdsWithin_le_nhds)
  exact ⟨u, v, hsub ⟨huU, hvV⟩, hnu, hnv, hp, hq⟩

#print axioms odd_unit_sign
#print axioms flag_signs

end MF25.ACFlagSigns
