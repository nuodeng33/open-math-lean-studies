module

public import StructureCompetition.BinaryForms.RatioUniqueness

/-! All disk roots are rotations of one branch, and the corresponding disk inverse is odd. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {H : ℂ[X]} {ζ q t : ℂ} {A B : ℂ → ℂ}

def inverseTrace (B : ℂ → ℂ) (q : ℂ) := q*B q

def turnedRatio (B : ℂ → ℂ) (ζ q : ℂ) := ζ*B (ζ*q)

theorem norm_root_unity (hd : 0<d) (hζ : ζ^d=1) : ‖ζ‖=1 := by
  rw [←pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hd.ne',←norm_pow,hζ,norm_one]

theorem disk_turn (hd : 0<d) (hζ : ζ^d=1) (hq : q∈unitDisk) : ζ*q∈unitDisk :=
  mem_disk.mpr (by rw [norm_mul,norm_root_unity hd hζ,one_mul];exact mem_disk.mp hq)

theorem RatioBranch.turned (h : RatioBranch d H B) (hζ : ζ^d=1) :
    RatioBranch d H (turnedRatio B ζ) := by
  have hv := fun (q : ℂ) (hq : q∈unitDisk) => disk_turn h.data.positive hζ hq
  refine ⟨h.data,continuousOn_const.mul (h.cont.comp (by fun_prop) hv),fun q hq => ?_,fun q hq => ?_⟩
  · have he := h.root _ (hv q hq)
    rw [ratioEquation,mul_pow,hζ,one_mul] at he
    rw [ratioEquation,turnedRatio,mul_pow,hζ,one_mul,←mul_assoc,mul_comm q ζ]
    exact he
  rw [turnedRatio,←mul_assoc,mul_comm q ζ]
  exact h.inside _ (hv q hq)

theorem RatioBranch.exhaust (h : RatioBranch d H B) (hq : q∈unitDisk)
    (he : ratioEquation d H q t=0) (ht : q*t∈unitDisk) :
    ∃ ζ : ℂ, ζ^d=1 ∧ turnedRatio B ζ q=t := by
  obtain ⟨T,hT,hx⟩ := h.data.lift hq he ht
  let ζ := T 0/B 0
  have hζ : ζ^d=1 := by
    rw [show ζ=_ from rfl,div_pow,hT.center,h.center,div_self h.data.center]
  refine ⟨ζ,hζ,((h.turned hζ).unique hT disk_zero ?_ hq).trans hx⟩
  rw [turnedRatio,mul_zero,div_mul_cancel₀ _ (h.nonzero disk_zero)]

theorem RatioBranch.distinct (h : RatioBranch d H B) (hq : q∈unitDisk)
    {η : ℂ} (hζ : ζ^d=1) (hη : η^d=1)
    (he : turnedRatio B ζ q=turnedRatio B η q) : ζ=η := by
  have hh := (h.turned hζ).unique (h.turned hη) hq he disk_zero
  rw [turnedRatio,turnedRatio,mul_zero,mul_zero] at hh
  exact mul_right_cancel₀ (h.nonzero disk_zero) hh

theorem RatioBranch.odd_inverse (h : RatioBranch d H B) (hq : q∈unitDisk) :
    inverseTrace B (-q)= -inverseTrace B q := by
  rw [inverseTrace,inverseTrace,h.even hq,neg_mul]

theorem RatioBranch.equation (h : RatioBranch d H B) (hq : q∈unitDisk) (hn : q≠0) :
    laurent d H (inverseTrace B q)=slitMap d q :=
  (ratio_iff hn (h.nonzero hq)).mp (h.root q hq)

end
end StructureCompetition.BinaryForms
