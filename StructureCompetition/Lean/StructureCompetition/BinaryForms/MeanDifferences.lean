module

public import StructureCompetition.BinaryForms.MeanProjection

/-! Commuting paired central differences with angular integration uses only continuity and linearity. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open MeasureTheory

def HasAngularMean (f : ℝ → ℂ → ℝ) (g : ℂ → ℝ) : Prop :=
  ∀ z, Continuous (fun s => f s z) ∧ (∫ s : ℝ in (0)..(2*π), f s z)=g z

variable {f : ℝ → ℂ → ℝ} {g : ℂ → ℝ}

theorem HasAngularMean.difference (h : HasAngularMean f g) (v : ℂ) :
    HasAngularMean (fun s => centered v (f s)) (centered v g) := by
  intro z
  have hp := h (z+v)
  have hn := h (z-v)
  refine ⟨(hp.1.sub hn.1).div_const _,?_⟩
  simp only [centered]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hp.1.intervalIntegrable _ _) (hn.1.intervalIntegrable _ _),
    hp.2,hn.2]

theorem HasAngularMean.iterated (h : HasAngularMean f g) (V : List ℂ) :
    HasAngularMean (fun s => paired V (f s)) (paired V g) := by
  induction V with
  | nil => exact h
  | cons v V ih => exact (ih.difference v).difference v

theorem paired_mean (d : ℕ) (V : List ℂ) (a : ℝ) (z : ℂ) :
    Continuous (fun s => paired V (fun w => |coordAt (s+a) w|^d) z) ∧
    (∫ s : ℝ in (0)..(2*π), paired V (fun w => |coordAt (s+a) w|^d) z)=
      meanWeight d*paired V (planePower d) z := by
  have h : HasAngularMean (fun s z => |coordAt (s+a) z|^d)
      (fun z => meanWeight d*planePower d z) :=
    fun z => ⟨proj_continuous d a z,projection_mean d a z⟩
  rw [←paired_scale]
  exact h.iterated V z

end
end StructureCompetition.BinaryForms
