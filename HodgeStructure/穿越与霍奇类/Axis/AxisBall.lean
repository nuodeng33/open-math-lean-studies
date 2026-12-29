import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace Axis

variable {ι : Type} [Fintype ι]

def sq (x : ι → ℝ) := ∑ i, x i ^ 2

def Ball (ι : Type) [Fintype ι] := {x : ι → ℝ // sq x ≤ 1}

def flip (x : Ball ι) : Ball ι := ⟨-x.val, by simpa [sq] using x.property⟩

theorem flip_flip (x : Ball ι) : flip (flip x) = x := by
  apply Subtype.ext
  change - -x.val = x.val
  exact neg_neg _

def Active (x : Ball ι) : Prop := sq x.val = 1

theorem flip_active {x : Ball ι} (h : Active x) : Active (flip x) := by
  simpa [Active,flip,sq] using h

theorem moved {x : Ball ι} (h : Active x) : flip x ≠ x := by
  intro e
  have t (i : ι) : -x.val i = x.val i := congrFun (congrArg Subtype.val e) i
  have z (i : ι) : x.val i = 0 := by linarith [t i]
  unfold Active sq at h
  simp [z] at h

def weight (x y : Ball ι) := 1 - ∑ i, x.val i * y.val i

theorem double (x y : Ball ι) :
    2*weight x y = (1-sq x.val)+(1-sq y.val)+
      ∑ i, (x.val i - y.val i)^2 := by
  have e : ∑ i, (x.val i - y.val i)^2 =
      (∑ i, x.val i^2) - 2 * (∑ i, x.val i * y.val i) + ∑ i, y.val i^2 := by
    rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  unfold weight sq
  linarith

theorem nonneg (x y : Ball ι) : 0 ≤ weight x y := by
  have h : 0 ≤ ∑ i, (x.val i - y.val i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith [x.property,y.property,double x y]

theorem equality (x y : Ball ι) : weight x y = 0 ↔ Active x ∧ y=x := by
  constructor
  · intro hz
    have h : 0 ≤ ∑ i, (x.val i - y.val i)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have e := double x y
    have s : ∑ i, (x.val i - y.val i)^2 = 0 := by
      linarith [x.property,y.property]
    refine ⟨show sq x.val = 1 by linarith [x.property,y.property],?_⟩
    apply Subtype.ext
    funext i
    have q := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x.val i - y.val i))).mp
      s i (mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp q)).symm
  · rintro ⟨h,rfl⟩
    unfold Active sq at h
    unfold weight
    simp_rw [← pow_two]
    exact sub_eq_zero.mpr h.symm

end Axis
