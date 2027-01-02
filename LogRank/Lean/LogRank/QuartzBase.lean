module

public import LogRank.FrostShrink
public import LogRank.FrostWitnessBase

/-! Independent choice of the marked block size at a fixed tensor length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Quartz

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d h t a e : ℕ}
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

def active (d h a : ℕ) : Finset (Fin (length d*(d*a))) :=
  if k : (d+1)*(h*a) ≤ length d*(d*a) then
    (univ : Finset (Fin ((d+1)*(h*a)))).map (Fin.castLEEmb k)
  else ∅

theorem space (hd : 16 ≤ d) (hl : 256*h ≤ length d) (a : ℕ) :
    128*((d+1)*(h*a)) ≤ length d*(d*a) := by
  calc
    _ ≤ 128*((2*d)*(h*a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (256*h)*(d*a) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hl

theorem active_card (hd : 16 ≤ d) (hl : 256*h ≤ length d) (a : ℕ) :
    (Quartz.active d h a).card = (d+1)*(h*a) := by
  have k : (d+1)*(h*a) ≤ length d*(d*a) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans (space hd hl a)
  simp [Quartz.active,k]

def detector (d h : ℕ) (Q : Matrix Z (H × L) ℝ) (a : ℕ) :
    Matrix (Match.Output H L Z (length d*(d*a))) (Match.Words H L (length d*(d*a))) ℝ :=
  Match.detector Q (Quartz.active d h a) (d*(h*a))

def Smooth (Q : Matrix Z (H × L) ℝ) (d t h a : ℕ)
    (P : Matrix (Frost.Words H L d a) (Frost.Words H L d a) ℝ) :=
  Shrink (Quartz.detector d h Q a)ᵀ (Frost.ridge d t (d*(h*a))) P

theorem smooth_exists (ht : 0 < t) (Q : Matrix Z (H × L) ℝ) (d h a : ℕ) :
    ∃ P, Quartz.Smooth Q d t h a P := by
  exact shrink_exists _ (by unfold Frost.ridge; positivity)

end LogRank.Quartz
