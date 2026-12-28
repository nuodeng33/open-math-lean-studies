module

public import StructureCompetition.ThreeShared.Tower
public import Mathlib.Tactic.Algebra.Basic

/-! Two fixed products store G and the correction for A. One additional gate can share its second factor with the whole tail. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

def firstProduct : ℝ[X] := (R-X)*((1/2:ℝ) • T + R + X + L)
def correction : ℝ[X] := (R+X)*((1/2:ℝ) • T - R + X)
def freePart : ℝ[X] := T - (1/8:ℝ) • (R+X)

abbrev sixSpace : Reg := augment (augment V firstProduct) correction
abbrev sevenSpace : Reg := augment sixSpace (T*freePart)

theorem extract_G : G = firstProduct + correction - T := by
  rw [G,firstProduct,correction,R]
  unfold T Prefix.T
  algebra

theorem extract_A : A = T*freePart + (1/4:ℝ) • (correction - X^2) := by
  rw [A,correction,freePart]
  algebra

theorem six : Program initial 6 sixSpace := by
  have h := (program_V P).gate (V.sub_mem mem_R mem_X)
    (V.add_mem (V.add_mem (V.add_mem (V.smul_mem (1/2:ℝ) mem_T) mem_R) mem_X) mem_L)
  exact h.gate (old_mem (V.add_mem mem_R mem_X))
    (old_mem (V.add_mem (V.sub_mem (V.smul_mem (1/2:ℝ) mem_T) mem_R) mem_X))

lemma into_six : V ≤ sixSpace := le_sup_left.trans le_sup_left

lemma free_mem : freePart ∈ V :=
  V.sub_mem mem_T (V.smul_mem _ (V.add_mem mem_R mem_X))

theorem G_six : G ∈ sixSpace := by
  rw [extract_G]
  exact sixSpace.sub_mem (sixSpace.add_mem (old_mem (new_mem _ _))
    (new_mem _ _)) (into_six mem_T)

theorem seven : Program initial 7 sevenSpace :=
  six.gate (into_six mem_T) (into_six free_mem)

theorem base_seven : W ≤ sevenSpace := by
  have incl : sixSpace ≤ sevenSpace := le_sup_left
  apply augment_le (augment_le (into_six.trans incl) (incl G_six))
  rw [extract_A]
  exact sevenSpace.add_mem (new_mem _ _) (incl (sixSpace.smul_mem _
    (sixSpace.sub_mem (new_mem _ _) (into_six mem_X2))))

def output : ℕ → Reg
  | 0 => sevenSpace
  | k+1 => augment (output k) (extra k)

theorem output_contains (k : ℕ) : tower k ≤ output k := by
  induction k with
  | zero => exact base_seven
  | succ k ih =>
    rw [tower,output]
    exact sup_le_sup_right ih _

theorem full_program (k : ℕ) : Program initial (7+k) (output k) := by
  induction k with
  | zero => exact seven
  | succ k ih =>
    have h := (base_le k).trans (output_contains k)
    rw [output]
    cases k with
    | zero =>
      rw [extra,pow_zero,mul_one]
      exact ih.gate (h mem_G) (h (V_le mem_T))
    | succ j =>
      rw [extra_succ]
      exact ih.gate (show extra j ∈ output (j+1) from new_mem _ _) (h (V_le mem_H))

theorem joint {m : ℕ} (hm : 6 ≤ m) :
    ∃ S, Program initial (m+1) S ∧ targets m ≤ S := by
  refine ⟨output (m-6),?_,output_contains _⟩
  rw [show m+1=7+(m-6) by omega]
  exact full_program _

end

end StructureCompetition.ThreeShared
