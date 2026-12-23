module

public import StructureCompetition.BinaryForms.HarnackLower

/-! Zero-free normalized derivative modes obey a Harnack and a sharp radius-dependent coefficient bound. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric InnerProductSpace

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b r : ℝ}

theorem CriticalFrame.mode_harnack (h : CriticalFrame d P b S) (hd : 0<d)
    (ha : FourierData d P A) {z : ℂ} (hz : ‖z‖<1) :
    ‖(criticalModes d A).eval z‖≤(topAmplitude d P/2)^((1-‖z‖)/(1+‖z‖)) := by
  let f (z : ℂ) := (criticalModes d A).eval z
  have hc : Differentiable ℂ f := (criticalModes d A).differentiable
  have hh : HarmonicOnNhd (potential f) unitDisk := fun w hw =>
    ((hc.differentiableOn.analyticOnNhd disk_open w hw).harmonicAt_log_norm
      (h.criticalModes_ne hd ha (mem_disk.mp hw).ne)).neg
  have hv (w) (hw : w∈unitDisk) : 0≤potential f w := by
    have hn : ‖f w‖≤1 := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 1)
        isBounded_ball hc.diffContOnCl _ (subset_closure hw)
      intro u hu
      apply ha.unit_circle hd h.unit.le
      have ht := frontier_ball_subset_sphere hu
      rwa [mem_sphere,dist_zero_right] at ht
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hn)
  have ht := harnack_disk hh hv (mem_disk.mpr hz)
  unfold potential f at ht
  rw [ha.criticalModes_center hd] at ht
  rw [Real.rpow_def_of_pos (div_pos h.top_positive (by norm_num)),
    ←Real.log_le_iff_le_exp (norm_pos_iff.mpr (h.criticalModes_ne hd ha hz.ne))]
  linarith only [ht]

theorem FourierData.circle_size (h : FourierData d P A) (hj : 2*j<d) (hr : 0<r) :
    ‖circleProfile d A r (d-j)‖=realAmplitude d A j*mode d j/(2*d)*r^j := by
  have hm : 0<mode d j := sub_pos.mpr (by exact_mod_cast hj)
  rw [circleProfile,diffMode,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    Nat.sub_sub_self (show j≤d by omega),norm_div,norm_mul,norm_mul,
    h.reflection j (by omega),Complex.norm_conj,Complex.norm_I,mul_one,
    show mode d (d-j)= -mode d j by rw [mode,mode,Nat.cast_sub (by omega : j≤d)];ring,
    Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hm,Complex.norm_natCast,
    realAmplitude,abs_of_nonneg (amplitude_nonnegative _ hj),amplitudeAt,ite_eq_right hj.ne]
  ring

theorem CriticalFrame.radial_amplitude (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hj : 2*j<d) (hr : 0<r) (hu : r<1) :
    realAmplitude d A j≤2*d/mode d j*r⁻¹^j*(topAmplitude d P/2)^((1-r)/(1+r)) := by
  have hd : 0<d := by omega
  have hv := radial_extract A (show d-j≤d by omega) r
    (M := (topAmplitude d P/2)^((1-r)/(1+r)))
    (fun z hz => by
      have hk := h.mode_harnack hd ha (hz.trans_lt hu)
      rwa [hz] at hk) hr
  rw [ha.circle_size hj hr] at hv
  have hp : 0<mode d j := sub_pos.mpr (by exact_mod_cast hj)
  rw [inv_pow]
  field_simp at hv ⊢
  exact hv

theorem CriticalFrame.quarter_bound (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hj : 2*j<d) :
    realAmplitude d A j≤2*d/mode d j*4^j*(topAmplitude d P/2)^((3:ℝ)/5) := by
  have hv := h.radial_amplitude ha hj (by norm_num : (0:ℝ)<1/4) (by norm_num)
  norm_num at hv ⊢
  exact hv

end
end StructureCompetition.BinaryForms
