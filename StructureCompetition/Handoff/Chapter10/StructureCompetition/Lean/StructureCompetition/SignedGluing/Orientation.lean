module

public import StructureCompetition.SignedGluing.Rate

/-!
# Choosing one common signed residue

SIGNED-GLUING.md §2. The test applies to each approximating octic.
A shift in the degree-three row changes the residue by precisely that shift.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def residue (P : Prefix) := P.h-P.u*P.v/2

def orient (σ : Bool) (a : ℝ) := if σ then a else -a

def choice (σ : Bool) (η e : ℝ) := orient σ (max |η| e)

def vary (P : Prefix) (t : ℝ) : Prefix := {P with h3 := P.h3+t}

theorem residue_rows (P : Prefix) : residue P = P.h3-P.h6*P.h5/2 := by
  unfold residue Prefix.h Prefix.u Prefix.v
  ring

theorem vary_h (P : Prefix) (t : ℝ) : (vary P t).h = P.h+t := by
  simp only [vary,Prefix.h,Prefix.u,Prefix.v]
  ring

theorem vary_residue (P : Prefix) (t : ℝ) : residue (vary P t) = residue P+t := by
  rw [residue,vary_h,residue]
  change P.h+t-P.u*P.v/2=P.h-P.u*P.v/2+t
  ring

variable {σ : Bool} {η a e : ℝ}

theorem orient_abs (σ : Bool) (x : ℝ) : |orient σ x| = |x| := by
  cases σ <;> simp [orient]

theorem same_side (ha : 0 ≤ orient σ a) : orient σ |a| = a := by
  cases σ
  · simp [orient] at ha
    simp [orient,abs_of_nonpos ha]
  simp [orient] at ha
  simp [orient,abs_of_nonneg ha]

theorem side_distance (ha : 0 ≤ orient σ a) (x : ℝ) :
    |orient σ x-a| = |x-(|a|)| := by
  conv_lhs => rhs; rhs; rw [← same_side ha]
  rw [show orient σ x-orient σ |a| = orient σ (x-|a|) by
      cases σ <;> simp [orient]
      ring,orient_abs]

theorem choice_side (σ : Bool) (η e : ℝ) : 0 ≤ orient σ (choice σ η e) := by
  cases σ <;> simp [orient,choice]

theorem choice_distance (he : 0 ≤ e) (ha : 0 ≤ orient σ a) :
    |choice σ η e - a| ≤ |a-η|+e := by
  rw [choice,side_distance ha,abs_sub_comm]
  calc
    _ ≤ |(|a|)-(|η|)| + |(|η|)-max |η| e| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (abs_abs_sub_abs_le_abs_sub _ _) (by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
      rcases le_total |η| e with h|h
      · rw [max_eq_right h]
        linarith only [abs_nonneg η]
      rw [max_eq_left h,sub_self,neg_zero]
      exact he)

theorem common_distance (he : 0 ≤ e) (ha : 0 ≤ orient σ a) :
    |choice σ η e - η| ≤ 2*|a-η|+e := by
  apply (abs_sub_le _ a _).trans
  linarith only [choice_distance (η:=η) he ha]

end
end StructureCompetition.SignedGluing
