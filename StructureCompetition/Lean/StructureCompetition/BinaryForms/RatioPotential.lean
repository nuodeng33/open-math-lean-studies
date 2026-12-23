module

public import StructureCompetition.BinaryForms.DiskSymmetry
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! After inversion the harmonic correction is an even nonnegative function on the punctured disk. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric InnerProductSpace

variable {d : ℕ} {H : ℂ[X]} {q : ℂ} {B : ℂ → ℂ} {ρ : ℝ}

def potential (B : ℂ → ℂ) (q : ℂ) := -Real.log ‖B q‖

theorem RatioBranch.holomorphic (h : RatioBranch d H B) : DifferentiableOn ℂ B unitDisk :=
  fun _ hq => (h.diff hq).differentiableWithinAt

theorem RatioBranch.nonnegative (h : RatioBranch d H B) (hq : q∈unitDisk) (hn : q≠0) :
    0≤potential B q := by
  have hd : DifferentiableOn ℂ (inverseTrace B) unitDisk := differentiableOn_id.mul h.holomorphic
  have hv := Complex.norm_le_norm_of_mapsTo_ball hd
    (fun z hz => ball_subset_closedBall (h.inside _ hz)) (by simp [inverseTrace]) (mem_disk.mp hq)
  rw [inverseTrace,norm_mul] at hv
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
    ((mul_le_iff_le_one_right (norm_pos_iff.mpr hn)).mp hv))

theorem RatioBranch.potential_zero (h : RatioBranch d H B) :
    potential B 0= -Real.log ‖H.eval 0‖/d := by
  have hd : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr h.data.positive.ne'
  rw [potential,←h.center,norm_pow,Real.log_pow]
  field_simp

theorem RatioBranch.potential_even (h : RatioBranch d H B) (hq : q∈unitDisk) :
    potential B (-q)=potential B q := by
  rw [potential,potential,h.even hq]

theorem RatioBranch.harmonic (h : RatioBranch d H B) (hρ : ρ<1) :
    HarmonicOnNhd (potential B) (closedBall 0 ρ) := by
  intro q hq
  have hv : q∈unitDisk := closedBall_subset_ball hρ hq
  exact ((h.holomorphic.analyticOnNhd disk_open q hv).harmonicAt_log_norm (h.nonzero hv)).neg

theorem RatioBranch.average (h : RatioBranch d H B) (h₀ : 0<ρ) (hρ : ρ<1) :
    Real.circleAverage (potential B) 0 ρ=potential B 0 :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rw [abs_of_pos h₀];exact h.harmonic hρ)

end
end StructureCompetition.BinaryForms
