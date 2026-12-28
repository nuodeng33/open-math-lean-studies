module

public import StructureCompetition.PencilSelection.CubicWindows

/-!
# Simple real cubic-test roots and quantitative corrections

ONE-DIRECTION.md §2. The intervals are contained in the two stated
2^-19 windows. The derivative of the first cubic test is strictly
negative at both selected parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure CubicRoot (D : Chart) (P : Prefix) (t : ℝ) : Prop where
  root : (D.fiber P t).cubic P = 0
  mass : 1/32 < (D.fiber P t).p
  separation : 1/128 < |2*(D.fiber P t).separator P|
  simple : deriv (fun x => (D.fiber P x).cubic P) t < 0

variable {D : Chart} {P : Prefix} {A G : ℝ[X]} {t : ℝ}

theorem CubicRoot.marked (h : CubicRoot D P t) (hh : P.h ≠ 0) (hr : Realizes P A G D) :
    mark P (A+C ((D.fiber P t).correction P)*X^3) G t := by
  have hd : (D.fiber P t).separator P ≠ 0 := by
    intro he
    have h₁ := h.separation
    rw [he,mul_zero,abs_zero] at h₁
    norm_num at h₁
  exact cubic_mark hh ((by norm_num : (0:ℝ)<1/32).trans h.mass) hd h.root (hr t)

theorem cubic_guard_spec (z : InBox) (x : CheckedScalar)
    (h : cubicGuards z x = true)
    (hr : ((seedChart z.val).fiber (seedPrefix z.val) x.val).cubic (seedPrefix z.val) = 0) :
    CubicRoot (seedChart z.val) (seedPrefix z.val) x.val := by
  let D := seedChart z.val
  let P := seedPrefix z.val
  let E := D.fiber P x.val
  simp only [cubicGuards,Bool.and_eq_true] at h
  have hp : 0 < 32*E.p-(1:ℕ) := CheckedScalar.pos h.1.1
  have hs : E.cubicSlope (D.velocity P x.val) P < 0 := CheckedScalar.neg h.1.2
  have ht : 0 < (256*E.separator P)^2-(1:ℕ) := CheckedScalar.pos h.2
  rw [Nat.cast_one] at hp ht
  refine ⟨hr,?_,?_,?_⟩
  · change 1/32 < E.p
    linarith only [hp]
  · change 1/128 < |2*E.separator P|
    apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
    rw [sq_abs]
    linarith only [ht]
  rw [(D.cubic_derivative P x.val).deriv]
  exact hs

theorem left_cubic_window (x : rootWindow leftCubic) :
    |x.val+599313/1000000| < 1/2^19 ∧ x.val < 0 := by
  obtain ⟨hl,hu⟩ := x.property
  norm_num [jetScalar,rootMargin,leftCubic,jetUnit] at hl hu
  rw [abs_lt]
  constructor
  · constructor <;> linarith
  linarith

theorem right_cubic_window (y : rootWindow rightCubic) :
    |y.val-515264/1000000| < 1/2^19 ∧ 0 < y.val := by
  obtain ⟨hl,hu⟩ := y.property
  norm_num [jetScalar,rootMargin,rightCubic,jetUnit] at hl hu
  rw [abs_lt]
  constructor
  · constructor <;> linarith
  linarith

end
end StructureCompetition.PencilSelection
