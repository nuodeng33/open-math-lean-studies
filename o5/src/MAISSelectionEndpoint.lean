module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-!
# Finite face spectral estimate for MAIS O5

In the eigenbasis of a face's real symmetric quadratic form, `w` is the
vector of squared coordinates of a unit point. The result supplies the
square-root gradient estimate used near a possible limiting eigenvalue.
-/

open Filter
open scoped BigOperators Topology

namespace MAIS.SelectionEndpoint

variable {ι : Type*}

private theorem shift_identity (s : Finset ι) (w a : ι → ℝ) (q c : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hq : ∑ i ∈ s, w i * a i = q) :
    ∑ i ∈ s, w i * (a i - c)^2 =
      (∑ i ∈ s, w i * (a i - q)^2) + (q - c)^2 := by
  have hz : ∑ i ∈ s, w i * (a i - q) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, hq, one_mul, sub_self]
  calc
    _ = ∑ i ∈ s, (w i * (a i - q)^2 +
        (2 * (q - c)) * (w i * (a i - q)) + w i * (q - c)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, hz]

/-- The spectral variance controls the absolute Rayleigh-quotient gap near `c`.
The separation hypothesis permits a repeated eigenvalue at `c`. -/
theorem halfGap_mul_abs_le_variance (s : Finset ι) (w a : ι → ℝ) (q c h : ℝ)
    (hw₀ : ∀ i ∈ s, 0 ≤ w i)
    (hw : ∑ i ∈ s, w i = 1) (hq : ∑ i ∈ s, w i * a i = q)
    (hh : 0 < h) (hgap : ∀ i ∈ s, a i = c ∨ h ≤ |a i - c|)
    (hnear : |q - c| ≤ h / 2) :
    (h / 2) * |q - c| ≤ ∑ i ∈ s, w i * (a i - q)^2 := by
  have hsum : ∑ i ∈ s, w i * (a i - c) = q - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, hq, one_mul]
  have htri : |q - c| ≤ ∑ i ∈ s, w i * |a i - c| := by
    rw [← hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl (fun i hi => by rw [abs_mul, abs_of_nonneg (hw₀ i hi)])
  have hs : h * (∑ i ∈ s, w i * |a i - c|) ≤ ∑ i ∈ s, w i * (a i - c)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases hgap i hi with heq | hsep
    · simp [heq]
    · have hm := mul_le_mul_of_nonneg_right hsep (abs_nonneg (a i - c))
      have hw_m := mul_le_mul_of_nonneg_left hm (hw₀ i hi)
      rw [← pow_two, sq_abs] at hw_m
      convert hw_m using 1; ring
  have hshift := shift_identity s w a q c hw hq
  have hb := (mul_le_mul_of_nonneg_left htri hh.le).trans hs
  rw [hshift] at hb
  have hp := mul_le_mul_of_nonneg_right hnear (abs_nonneg (q - c))
  rw [← pow_two, sq_abs] at hp
  linarith

/-- Coordinatewise convergence stabilizes a finite key set away from equality. -/
theorem eventually_keySet_eq {T : Type*} [Finite ι] {l : Filter T}
    (weight : T → ι → ℝ) (limit : ι → ℝ) (ε : ℝ)
    (ht : ∀ i, Tendsto (fun t => weight t i) l (𝓝 (limit i)))
    (hne : ∀ i, limit i ≠ ε) :
    ∀ᶠ t in l, {i | ε ≤ weight t i} = {i | ε ≤ limit i} := by
  have hi : ∀ i ∈ (Set.univ : Set ι), ∀ᶠ t in l, ε ≤ weight t i ↔ ε ≤ limit i := by
    intro i _
    rcases lt_or_gt_of_ne (hne i) with hlt | hgt
    · filter_upwards [(ht i).eventually_lt_const hlt] with t ht'
      simp [not_le_of_gt ht', not_le_of_gt hlt]
    · filter_upwards [(ht i).eventually_const_lt hgt] with t ht'
      simp [ht'.le, hgt.le]
  filter_upwards [(Filter.eventually_all_finite Set.finite_univ).2 hi] with t ht'
  ext i
  exact ht' i (Set.mem_univ i)

#print axioms halfGap_mul_abs_le_variance
#print axioms eventually_keySet_eq

end MAIS.SelectionEndpoint
