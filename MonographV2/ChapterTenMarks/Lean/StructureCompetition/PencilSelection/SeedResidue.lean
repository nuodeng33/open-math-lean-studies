module

public import StructureCompetition.PencilSelection.SixRows

/-!
# The octic residual stays strictly negative in the entire box

ONE-DIRECTION.md §1. Four coarse sign bounds suffice at the fixed
quartic coefficient -1/2. The bounds are proved for every point of
the closed dyadic box directly from the signed integer proposals.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def seedSigns (s : List ℤ) : Prop :=
  (jetUnit:ℤ) ≤ 8*s[0]?.getD 0 ∧ (jetUnit:ℤ) ≤ 8*s[1]?.getD 0 ∧
    8*s[2]?.getD 0 ≤ -(jetUnit:ℤ) ∧ 8*s[4]?.getD 0 ≤ -(jetUnit:ℤ)

theorem seed_signs : seedSigns jetSeed := by
  unfold seedSigns
  decide +kernel

variable {p x : SeedVector} {s : List ℤ}

theorem box_close (hx : x ∈ jetBox p) (i : ℕ) : |slot i x-slot i p| < 1/8 := by
  rw [← slot_sub]
  have ht : ‖x-p‖ ≤ jetRadius := by rw [← dist_eq_norm];exact Metric.mem_closedBall.mp hx
  exact (slot_abs _ _).trans_lt (ht.trans_lt (by norm_num [jetRadius]))

theorem box_positive (hx : x ∈ jetBox (seedPoint s)) (i : ℕ) (hi : i < 43)
    (hs : (jetUnit:ℤ) ≤ 8*s[i]?.getD 0) : 0 < slot i x := by
  have hc : (jetUnit:ℝ) ≤ 8*((s[i]?.getD 0 : ℤ):ℝ) := by exact_mod_cast hs
  have he : 1/8 ≤ slot i (seedPoint s) := by
    rw [slot,dite_eq_left hi,seedPoint,le_div_iff₀ jetUnit_pos]
    linarith
  linarith only [he,(abs_lt.mp (box_close hx i)).1]

theorem box_negative (hx : x ∈ jetBox (seedPoint s)) (i : ℕ) (hi : i < 43)
    (hs : 8*s[i]?.getD 0 ≤ -(jetUnit:ℤ)) : slot i x < 0 := by
  have hc : 8*((s[i]?.getD 0 : ℤ):ℝ) ≤ -(jetUnit:ℝ) := by exact_mod_cast hs
  have he : slot i (seedPoint s) ≤ -(1/8) := by
    rw [slot,dite_eq_left hi,seedPoint,div_le_iff₀ jetUnit_pos]
    linarith
  linarith only [he,(abs_lt.mp (box_close hx i)).2]

theorem seed_residue (hx : x ∈ jetBox seedCenter) : (seedPrefix x).h < 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := seed_signs
  have he := box_positive hx 0 (by decide) ha
  have hf := box_positive hx 1 (by decide) hb
  have hg := box_negative hx 2 (by decide) hc
  have hh := box_negative hx 4 (by decide) hd
  rw [show (seedPrefix x).h = slot 4 x-slot 1 x*slot 0 x+slot 2 x/2-slot 0 x by
    simp only [seedPrefix,Prefix.h,Prefix.u,Prefix.v];ring]
  linarith only [he,hg,hh,mul_pos hf he]

end
end StructureCompetition.PencilSelection
