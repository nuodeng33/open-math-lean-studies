module

public import StructureCompetition.BinaryForms.CriticalModes

/-! Fourier extraction on any concentric circle by a finite grid of d+1 sample points. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b : ℝ}

theorem CriticalFrame.criticalModes_ne (h : CriticalFrame d P b S) (hd : 0<d)
    (ha : FourierData d P A) {z : ℂ} (hz : ‖z‖≠1) :
    (criticalModes d A).eval z≠0 := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0<2)
  have hw : ‖w‖≠1 := fun he => hz (by rw [norm_pow,he,one_pow])
  intro he
  have ht := criticalModes_square hd A w
  rw [he,mul_zero] at ht
  exact mul_ne_zero Complex.I_ne_zero (h.disk_regular hd ha hw) ht.symm

def circleProfile (d : ℕ) (A : ℕ → ℂ) (r : ℝ) (j : ℕ) :=
  diffMode d A j/d*(r:ℂ)^(d-j)

theorem mode_circle (d : ℕ) (A : ℕ → ℂ) (r t : ℝ) :
    (criticalModes d A).eval (radiusPoint (cis (2*t)) r)=
      cis (d*t)*trigSum d (circleProfile d A r) t := by
  rw [criticalModes_value,trigSum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have ht := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [radiusPoint,mul_pow,←cis_mul,show ((d-j:ℕ):ℝ)*(2*t)=d*t+mode d j*t by
    unfold mode
    rw [Nat.cast_sub ht]
    ring,cis_add,circleProfile]
  ring

theorem radial_extract (A : ℕ → ℂ) (hj : j≤d) (r : ℝ) {M : ℝ}
    (hm : ∀ z : ℂ, ‖z‖=r → ‖(criticalModes d A).eval z‖≤M) (hr : 0<r) :
    ‖circleProfile d A r j‖≤M := by
  have hv (t : ℝ) : ‖trigSum d (circleProfile d A r) t‖≤M := by
    have hh := hm _ (radius_norm _ (circle_norm (2*t)) hr)
    rwa [mode_circle,norm_mul,circle_norm,one_mul] at hh
  have hp : 0<((d+1:ℕ):ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [←Complex.norm_natCast,←norm_mul,←trig_extract (Finset.mem_range.mpr (by omega : j<d+1))]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i∈Finset.range (d+1), M)
  · apply Finset.sum_le_sum
    intro n _
    rw [norm_mul,Complex.norm_conj,circle_norm,mul_one]
    exact hv _
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Complex.norm_natCast,mul_comm]

theorem FourierData.unit_circle (h : FourierData d P A) (hd : 0<d) (hf : Feasible d P)
    (z : ℂ) (hz : ‖z‖=1) : ‖(criticalModes d A).eval z‖≤1 := by
  let t := z.arg/2
  have he : z=radiusPoint (cis (2*t)) 1 := by
    rw [radius_one,show 2*t=z.arg by unfold t;ring,unit_cis hz]
  have hh : trigSum d (circleProfile d A 1) t=(traceForm d (rotor d P) t:ℂ)/d := by
    rw [h.derivative,trigSum,trigSum,Finset.sum_div]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [circleProfile,Complex.ofReal_one,one_pow,mul_one,div_mul_eq_mul_div]
  rw [he,mode_circle,hh,norm_mul,circle_norm,one_mul,←Complex.ofReal_natCast,
    ←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  linarith only [bernstein hd h.form hf t,sq_nonneg (traceForm d P t)]

end
end StructureCompetition.BinaryForms
