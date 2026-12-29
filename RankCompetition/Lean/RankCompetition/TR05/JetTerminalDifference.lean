module

public import RankCompetition.TR05.JetTerminalPairs

/-!
A mixed finite difference of the two weight sequences produces the required neighboring shifts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
variable (z : Seed A B)

def staircase (z : Seed A B) : ℕ → ℕ → Grid A B × Grid A B
  | 0,0 => 0
  | 0,j+1 => joint z 0 j
  | i+1,0 => -joint z i 0
  | i+1,j+1 => joint z (i+1) j - joint z i (j+1)

theorem edgeX (i : ℕ) :
    staircase z (i+1) 0 = motion z (i+1) 0 - motion z i 0 := by
  apply Prod.ext <;> funext p <;> cases i <;>
    simp [staircase,joint,motion,lastCell,rawCell,mainCell,outer,before_step,start,
      upto] <;> ring

theorem edgeY (j : ℕ) :
    staircase z 0 (j+1) = motion z 0 (j+1) - motion z 0 j := by
  apply Prod.ext <;> funext p <;>
    simp [staircase,joint,motion,lastCell,rawCell,mainCell,outer,before_step,start,
      upto] <;> ring

set_option maxHeartbeats 800000 in
theorem mixed_step (i j : ℕ) :
    staircase z (i+1) (j+1) =
      motion z (i+1) (j+1) - motion z i (j+1) - (motion z (i+1) j - motion z i j)
      + staircase z i j := by
  apply Prod.ext <;> funext p <;> cases i <;> cases j <;>
    simp [staircase,joint,motion,lastCell,rawCell,mainCell,outer,before_step,start,
      upto] <;> ring

variable {z} {R : Submodule ℝ (Grid A B × Grid A B)} (h : PairMoves N z R)
include h

theorem PairMoves.step (i j : ℕ) (hi : i<N) (hj : j<N) : staircase z i j ∈ R := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact R.zero_mem
    | succ j =>
      rw [edgeY]
      exact R.sub_mem (h.coupled _ _ hi hj) (h.coupled _ _ hi (by omega))
  | succ i ih =>
    cases j with
    | zero =>
      rw [edgeX]
      exact R.sub_mem (h.coupled _ _ hi hj) (h.coupled _ _ (by omega) hj)
    | succ j =>
      rw [mixed_step]
      exact R.add_mem (R.sub_mem
        (R.sub_mem (h.coupled _ _ hi hj) (h.coupled _ _ (by omega) hj))
        (R.sub_mem (h.coupled _ _ hi (by omega)) (h.coupled _ _ (by omega) (by omega))))
          (ih _ (by omega) (by omega))

end Terminal

end RankCompetition.TR05.Jet
