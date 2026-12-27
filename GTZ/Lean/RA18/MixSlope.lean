module

public import RA18.MixDerivative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A one-coordinate tilt increases a detected load at first order and the excess energy only at second order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {x : Fin n → ℝ} {J : Choice n r} {c : ℝ}

theorem slope_raw (hv : Vᵀ * V = 1) (hi : w i < sq (Vᵀ *ᵥ Pi.single i 1))
    (hs : ∀ j ∉ J.val, x j = 0) (hz : x i ≠ 0) (hc : 0 < c)
    (he : error V w x ≤ 0) (hg : error V w x = 0 → Decoder.principal V J.val w) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, error V w (step i x s) <
      c * ((2*s+s^2) * x i ^ 2 * (sq x - x i ^ 2) / sq x) := by
  have hp := sub_pos.mpr (room hi he hz)
  have ht : 0 < sq x := by linarith [sq_nonneg (x i)]
  rcases he.lt_or_eq with hlt|h0
  · have hct : ContinuousAt (fun s => error V w (step i x s)) 0 := by
      unfold error bill step sq
      fun_prop
    have hh : error V w (step i x 0) < 0 := by simpa only [step,zero_mul,zero_smul,add_zero] using hlt
    filter_upwards [((hct.eventually (gt_mem_nhds hh)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))), self_mem_nhdsWithin]
      with s hl hs'
    have hsp : 0 < s := hs'
    exact hl.trans_le (by positivity)
  have hq := stationary hv hs h0 (hg h0) hz
  let a := x i ^ 2 * (sq (Vᵀ *ᵥ Pi.single i 1) - w i)
  let b := x i ^ 2 * (sq x - x i ^ 2) / sq x
  have hb : 0 < b := by unfold b;positivity
  have hh : ∀ᶠ s : ℝ in 𝓝 0, s * a < c * ((2+s) * b) := by
    exact (isOpen_lt (show Continuous (fun s : ℝ => s * a) by fun_prop)
      (show Continuous (fun s : ℝ => c * ((2+s) * b)) by fun_prop)).mem_nhds
      (show (0:ℝ) * a < c * ((2+0) * b) by rw [zero_mul]; positivity)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h hs'
  have hsp : 0 < s := hs'
  rw [step_error,h0,hq]
  convert mul_lt_mul_of_pos_left h hsp using 1
  · unfold a;ring
  · unfold b;ring

theorem slope (hv : Vᵀ * V = 1) (hi : w i < sq (Vᵀ *ᵥ Pi.single i 1))
    (hs : ∀ j ∉ J.val, x j = 0) (hx : x ≠ 0) (hc : 0 < c)
    (he : error V w x ≤ 0) (hg : error V w x = 0 → Decoder.principal V J.val w) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let a := error V w (step i x s) / sq (step i x s)
      let b := c * (mass (step i x s) i - mass x i)
      a ≤ b ∧ (x i ≠ 0 → a < b) := by
  by_cases h0 : x i = 0
  · filter_upwards with s
    have hq : step i x s = x := by simp [step,h0]
    simp only [hq,sub_self,mul_zero,h0,ne_eq,not_true_eq_false,false_implies,and_true]
    exact div_nonpos_of_nonpos_of_nonneg he (sq_nonnegative _)
  filter_upwards [slope_raw hv hi hs h0 hc he hg,self_mem_nhdsWithin] with s h hs'
  have hsp : 0 < s := hs'
  have hh := div_lt_div_of_pos_right h (pos_sq (tilt_pos i hx hsp.le))
  rw [mul_div_assoc,← delta_mass i hx hsp.le] at hh
  exact ⟨hh.le,fun _ => hh⟩

end RA18.Weight.Mixture
