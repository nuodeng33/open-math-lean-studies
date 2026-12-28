module

public import StructureCompetition.SevenMarks.TestVariation

/-!
# Automatic drop at infinity and a second drop at a genuine marking

SEVEN-MARK-BOUND-CHECK.md §1. The affine polynomials have degree
at most 7, 7, 5, or respectively 6, 6, 4 when infinity is marked.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {n : ℕ} {f : ℝ[X]} {u : ℝ}

theorem Leading.drop (p : Leading n f 0 u) : f.natDegree ≤ n-1 := by
  by_cases he : f = 0
  · simp [he]
  have h := p.bound
  have hn : f.natDegree ≠ n := by
    intro hq
    exact (leadingCoeff_ne_zero.mpr he) (by rw [← coeff_natDegree,hq,p.head])
  omega

theorem Leading.twice (p : Leading n f 0 0) : f.natDegree ≤ n-2 := by
  by_cases he : f = 0
  · simp [he]
  have h := p.drop
  have hn : f.natDegree ≠ n-1 := by
    intro hq
    exact (leadingCoeff_ne_zero.mpr he) (by rw [← coeff_natDegree,hq,p.next])
  omega

variable (y : Curve)

theorem Curve.leadD : Leading 4 y.d (D y.axes (Q y.axes y.W))
    (dD y.axes (Q y.axes y.W) y.step) := by
  have ht := (((y.leading 1).mul (y.leading 2)).sub
    (((y.leading 0).mul (y.leading 5)).scale 2)).scale (2*y.axes.2.2)⁻¹
  simpa only [D,dD,d,mul_assoc] using ht

theorem Curve.leadF : Leading 4 y.f (left y.axes (Q y.axes y.W))
    (dLeft y.axes (Q y.axes y.W) y.step) :=
  ((y.leading 0).mul (y.leading 3)).add (y.leadD.scale _)

theorem Curve.leadG : Leading 4 y.g (right y.axes (Q y.axes y.W))
    (dRight y.axes (Q y.axes y.W) y.step) :=
  ((y.leading 0).mul (y.leading 4)).add (y.leadD.scale _)

theorem Curve.leadA : Leading 8 y.rA (Ra y.axes (Q y.axes y.W))
    (dRa y.axes (Q y.axes y.W) y.step) :=
  y.leadF.square.sub ((y.leading 1).square.mul y.leadD)

theorem Curve.leadB : Leading 8 y.rB (Rb y.axes (Q y.axes y.W))
    (dRb y.axes (Q y.axes y.W) y.step) :=
  y.leadG.square.sub ((y.leading 2).square.mul y.leadD)

theorem Curve.leadC : Leading 6 y.c₆ (C₆ y.axes (Q y.axes y.W))
    (dC₆ y.axes (Q y.axes y.W) y.step) :=
  ((y.leading 1).mul y.leadG).sub ((y.leading 2).mul y.leadF)

theorem Curve.degrees {y : Curve} (h : y.valid) :
    y.rA.natDegree ≤ 7 ∧ y.rB.natDegree ≤ 7 ∧ y.c₆.natDegree ≤ 5 := by
  obtain ⟨ha,hb,hc⟩ := square_tests h.1 y.W
  exact ⟨(ha ▸ y.leadA : Leading 8 y.rA 0 _).drop,
    (hb ▸ y.leadB : Leading 8 y.rB 0 _).drop,(hc ▸ y.leadC : Leading 6 y.c₆ 0 _).drop⟩

theorem Curve.smaller {y : Curve} (h : y.valid) (he : y.infinite) :
    y.rA.natDegree ≤ 6 ∧ y.rB.natDegree ≤ 6 ∧ y.c₆.natDegree ≤ 4 := by
  obtain ⟨ha,hb,hc⟩ := square_tests h.1 y.W
  obtain ⟨d,hd⟩ := he
  change y.step = tangent y.axes y.W d at hd
  obtain ⟨hu,hv,hw⟩ := tangent_tests h.1 y.W d
  have hu' := y.leadA
  have hv' := y.leadB
  have hw' := y.leadC
  rw [ha,hd,hu] at hu'
  rw [hb,hd,hv] at hv'
  rw [hc,hd,hw] at hw'
  exact ⟨hu'.twice,hv'.twice,hw'.twice⟩

end
end StructureCompetition.SevenMarks
