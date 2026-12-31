import PeriodLabel
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith

/-! A closed torus path with nonzero lift displacement reaches
the exact diameter for the maximum of the coordinate distances. -/

namespace PeriodPath
open Set

theorem antipode (z : ℤ) :
    ‖((↑z + 1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
  have hz : ((↑z : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
    exact ⟨z,by rw [zsmul_eq_mul,mul_one]⟩
  rw [AddCircle.coe_add,hz,zero_add]
  have h : 0 ≤ (1:ℝ) / 2 := by linarith
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_of_nonneg h,abs_one]),abs_of_nonneg h]

theorem traverses (f : unitInterval → ℝ) (hf : Continuous f) (a b : unitInterval)
    (h : f a + 1 ≤ f b) :
    ∃ t, ‖((f t) : UnitAddCircle)‖ = 1 / 2 := by
  let k : ℤ := ⌈f a - 1 / 2⌉
  have hlo : f a - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
  have hhi : (k : ℝ) < f a - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hm : (k:ℝ) + 1 / 2 ∈ Icc (f a) (f b) := ⟨by linarith, by linarith⟩
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
      (mem_univ a) (mem_univ b) hf.continuousOn hm
  exact ⟨t,by rw [ht]; exact antipode k⟩

theorem winds (f : unitInterval → ℝ) (hf : Continuous f)
    (loop : ((f 1) : UnitAddCircle) = ((f 0) : UnitAddCircle))
    (move : f 1 ≠ f 0) :
    ∃ t, ‖((f t) : UnitAddCircle)‖ = 1 / 2 := by
  have hc : ((f 1 - f 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,loop,sub_self]
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hc
  rw [zsmul_eq_mul,mul_one] at hz
  have hne : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact move (sub_eq_zero.mp hz.symm)
  rcases lt_or_gt_of_ne hne with hn | hp
  · have h : z ≤ -1 := by omega
    have he : (z:ℝ) ≤ -1 := by exact_mod_cast h
    exact traverses f hf 1 0 (by linarith)
  · have h : 1 ≤ z := by omega
    have he : 1 ≤ (z:ℝ) := by exact_mod_cast h
    exact traverses f hf 0 1 (by linarith)

variable {ι : Type*} [Fintype ι]

theorem diameter (x y : ι → UnitAddCircle) : dist x y ≤ 1/2 := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ (1:ℝ)/2)).mpr
  intro i
  simpa only [abs_one] using
    (AddCircle.norm_le_half_period (1:ℝ) (x := (x-y) i) one_ne_zero)

theorem exact_error (x y : unitInterval → ι → UnitAddCircle)
    (lift : unitInterval → ι → ℝ)
    (hlift : ∀ t i, ((lift t i) : UnitAddCircle) = x t i - y t i)
    (hc : ∀ i, Continuous fun t => lift t i)
    (hx : x 1 = x 0) (hy : y 1 = y 0) (hd : lift 1 ≠ lift 0) :
    ∃ t, dist (x t) (y t) = 1/2 := by
  have h : ∃ i, lift 1 i ≠ lift 0 i := by
    by_contra hn
    exact hd (funext fun i => by_contradiction fun h' => hn ⟨i,h'⟩)
  obtain ⟨i,hi⟩ := h
  obtain ⟨t,ht⟩ := winds (fun s => lift s i) (hc i)
    (by rw [hlift,hlift,hx,hy]) hi
  rw [hlift] at ht
  refine ⟨t, le_antisymm (diameter _ _) ?_⟩
  rw [← ht,← dist_eq_norm]
  exact dist_le_pi_dist (x t) (y t) i

theorem continuous_gap {I : Type*} [Countable I]
    (a : I → unitInterval → ι → UnitAddCircle) (ha : ∀ i, Continuous (a i))
    (sep : ∀ t, Function.Injective fun i => a i t)
    (s : unitInterval → ι → UnitAddCircle) (hs : Continuous s)
    (fits : ∀ t, ∃ i, s t = a i t) (close : s 1 = s 0)
    (target : unitInterval → ι → UnitAddCircle) (loop : target 1 = target 0)
    (lift : I → unitInterval → ι → ℝ)
    (hlift : ∀ j t i, ((lift j t i) : UnitAddCircle) = target t i - a j t i)
    (hc : ∀ j i, Continuous fun t => lift j t i)
    (hd : ∀ j, lift j 1 ≠ lift j 0) :
    ∃ t, dist (target t) (s t) = 1/2 := by
  obtain ⟨j,hj⟩ := choose_label a ha sep s hs fits
  exact exact_error target s (lift j) (fun t i => by rw [hj]; exact hlift j t i)
    (hc j) loop close (hd j)

end PeriodPath
