import SevenResidueJet
import SevenCubicTarget

/-! Closed forms for all packed arm coefficients used in the 39 rows. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Jet
open Radial (arm degreeAt)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

def half := val 211
def quarter := val 316

def fastArm (w : Fin 11 → Jet) (d : Fin 13 → Jet) (v : Jet) : ℕ → Jet
  | 0 => (d 10)
  | 1 => (d 9)
  | 2 => (((((d 0).mul ((d 1).mul (d 1))).add ((half.mul (d 1)).mul (d 2))).add ((quarter.mul ((d 2).mul (d 2))).mul v)).add (d 8))
  | 3 => (((((Jet.val 2).mul (d 0)).mul (d 1)).add (half.mul (d 2))).add (d 7))
  | 4 => (((d 0).add (d 1)).add ((d 2).mul v))
  | 5 => (Jet.val 1)
  | 6 => v
  | 12 => (d 11)
  | 13 => (((((((w 0).mul (d 8)).add ((w 2).mul (d 7))).add ((((Jet.val 2).mul (d 0)).mul (d 1)).mul (d 3))).add ((half.mul (d 1)).mul (d 4))).add ((half.mul (d 2)).mul (d 3))).add (((half.mul (d 2)).mul (d 4)).mul v))
  | 14 => ((((((((((Jet.val 2).mul (w 0)).mul (d 0)).mul (d 1)).add ((half.mul (w 0)).mul (d 2))).add ((w 1).mul (d 7))).add ((w 2).mul (d 1))).add (((w 2).mul (d 2)).mul v)).add (((Jet.val 2).mul (d 0)).mul (d 3))).add (half.mul (d 4)))
  | 15 => ((((((((Jet.val 2).mul (w 0)).mul (d 0)).add ((w 1).mul (d 1))).add (((w 1).mul (d 2)).mul v)).add (w 2)).add (d 3)).add ((d 4).mul v))
  | 16 => (((w 0).add (w 1)).add (((Jet.val 2).mul (w 2)).mul v))
  | 17 => (((Jet.val 2).mul (w 1)).mul v)
  | 24 => (((((d 0).mul ((d 3).mul (d 3))).add ((half.mul (d 3)).mul (d 4))).add ((quarter.mul ((d 4).mul (d 4))).mul v)).add (d 12))
  | 25 => (((((((((((((Jet.val 2).mul (w 0)).mul (d 0)).mul (d 3)).add ((half.mul (w 0)).mul (d 4))).add ((w 2).mul (d 3))).add (((w 2).mul (d 4)).mul v)).add ((w 3).mul (d 8))).add ((w 5).mul (d 7))).add ((((Jet.val 2).mul (d 0)).mul (d 1)).mul (d 5))).add ((half.mul (d 1)).mul (d 6))).add ((half.mul (d 2)).mul (d 5))).add (((half.mul (d 2)).mul (d 6)).mul v))
  | 26 => ((((((((((((((w 0).mul (w 0)).mul (d 0)).add ((w 0).mul (w 2))).add ((w 1).mul (d 3))).add (((w 1).mul (d 4)).mul v)).add (((w 2).mul (w 2)).mul v)).add ((((Jet.val 2).mul (w 3)).mul (d 0)).mul (d 1))).add ((half.mul (w 3)).mul (d 2))).add ((w 4).mul (d 7))).add ((w 5).mul (d 1))).add (((w 5).mul (d 2)).mul v)).add (((Jet.val 2).mul (d 0)).mul (d 5))).add (half.mul (d 6)))
  | 27 => (((((((((w 0).mul (w 1)).add ((((Jet.val 2).mul (w 1)).mul (w 2)).mul v)).add (((Jet.val 2).mul (w 3)).mul (d 0))).add ((w 4).mul (d 1))).add (((w 4).mul (d 2)).mul v)).add (w 5)).add (d 5)).add ((d 6).mul v))
  | 28 => ((((((w 1).mul (w 1)).mul v).add (w 3)).add (w 4)).add (((Jet.val 2).mul (w 5)).mul v))
  | 29 => (((Jet.val 2).mul (w 4)).mul v)
  | 36 => (((((((w 6).mul (d 8)).add ((w 7).mul (d 7))).add ((((Jet.val 2).mul (d 0)).mul (d 3)).mul (d 5))).add ((half.mul (d 3)).mul (d 6))).add ((half.mul (d 4)).mul (d 5))).add (((half.mul (d 4)).mul (d 6)).mul v))
  | 37 => ((((((((((((((((((((Jet.val 2).neg).mul (w 0)).mul (w 3)).mul (d 7)).add (((w 0).mul (w 4)).mul (d 7))).add ((((Jet.val 2).mul (w 0)).mul (d 0)).mul (d 5))).add ((half.mul (w 0)).mul (d 6))).add (((w 1).mul (w 3)).mul (d 7))).add ((w 2).mul (d 5))).add (((w 2).mul (d 6)).mul v)).add ((((Jet.val 2).mul (w 3)).mul (d 0)).mul (d 3))).add ((half.mul (w 3)).mul (d 4))).add ((w 5).mul (d 3))).add (((w 5).mul (d 4)).mul v)).add ((((Jet.val 2).mul (w 6)).mul (d 0)).mul (d 1))).add ((half.mul (w 6)).mul (d 2))).add ((w 6).mul (d 7))).add ((w 7).mul (d 1))).add (((w 7).mul (d 2)).mul v))
  | 38 => (((((((((((((((((((((Jet.val 2).mul (w 0)).mul (w 3)).mul (d 0)).sub ((((Jet.val 2).mul (w 0)).mul (w 3)).mul (d 1))).sub (((((Jet.val 2).mul (w 0)).mul (w 3)).mul (d 2)).mul v)).add (((w 0).mul (w 4)).mul (d 1))).add ((((w 0).mul (w 4)).mul (d 2)).mul v)).add ((w 0).mul (w 5))).add (((w 1).mul (w 3)).mul (d 1))).add ((((w 1).mul (w 3)).mul (d 2)).mul v)).add ((w 1).mul (d 5))).add (((w 1).mul (d 6)).mul v)).add ((w 2).mul (w 3))).add ((((Jet.val 2).mul (w 2)).mul (w 5)).mul v)).add ((w 4).mul (d 3))).add (((w 4).mul (d 4)).mul v)).add (((Jet.val 2).mul (w 6)).mul (d 0))).add ((w 6).mul (d 1))).add (((w 6).mul (d 2)).mul v)).add (w 7))
  | 39 => ((((((((((Jet.val 2).neg).mul (w 0)).mul (w 3)).add (((Jet.val 2).mul (w 0)).mul (w 4))).add (((Jet.val 2).mul (w 1)).mul (w 3))).add ((((Jet.val 2).mul (w 1)).mul (w 5)).mul v)).add ((((Jet.val 2).mul (w 2)).mul (w 4)).mul v)).add ((Jet.val 2).mul (w 6))).add (((Jet.val 2).mul (w 7)).mul v))
  | 40 => (((((((((Jet.val 4).neg).mul (w 0)).mul (w 3)).mul v).add ((((Jet.val 2).mul (w 0)).mul (w 4)).mul v)).add ((((Jet.val 2).mul (w 1)).mul (w 3)).mul v)).add ((((Jet.val 2).mul (w 1)).mul (w 4)).mul v)).add (((Jet.val 2).mul (w 6)).mul v))
  | 41 => (Jet.val 0)
  | _ => val 0

theorem half_tracks : Tracks (fun _ => 1/2) half :=
  Tracks.const (positive_quotient 1 2 211 (by decide) (by decide))

theorem quarter_tracks : Tracks (fun _ => 1/4) quarter :=
  Tracks.const (positive_quotient 1 4 316 (by decide) (by decide))

theorem tracks_arm {W : ℝ → Marks45.Eleven} {D : ℝ → Marks45.Thirteen} {V : ℝ → ℝ}
    {w : Fin 11 → Jet} {d : Fin 13 → Jet} {v : Jet}
    (hw : ∀ i, Tracks (fun t => W t i) (w i)) (hd : ∀ i, Tracks (fun t => D t i) (d i))
    (hv : Tracks V v) {n : ℕ} (hn : n < 48) (he : degreeAt n ≤ 24) :
    Tracks (fun t => arm (W t) (D t) (V t) n) (fastArm w d v n) := by
  have hhalf := half_tracks
  have hquarter := quarter_tracks
  unfold degreeAt at he
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Radial.arm_0]
    exact (hd 10)
  · simp only [Radial.arm_1]
    exact (hd 9)
  · simp only [Radial.arm_2]
    exact (((((hd 0).mul ((hd 1).sq)).add ((hhalf.mul (hd 1)).mul (hd 2))).add ((hquarter.mul ((hd 2).sq)).mul hv)).add (hd 8))
  · simp only [Radial.arm_3]
    exact (((((Tracks.num 2).mul (hd 0)).mul (hd 1)).add (hhalf.mul (hd 2))).add (hd 7))
  · simp only [Radial.arm_4]
    exact (((hd 0).add (hd 1)).add ((hd 2).mul hv))
  · simp only [Radial.arm_5]
    exact (Tracks.num 1)
  · simp only [Radial.arm_6]
    exact hv
  · simp only [Radial.arm_12]
    exact (hd 11)
  · simp only [Radial.arm_13]
    exact (((((((hw 0).mul (hd 8)).add ((hw 2).mul (hd 7))).add ((((Tracks.num 2).mul (hd 0)).mul (hd 1)).mul (hd 3))).add ((hhalf.mul (hd 1)).mul (hd 4))).add ((hhalf.mul (hd 2)).mul (hd 3))).add (((hhalf.mul (hd 2)).mul (hd 4)).mul hv))
  · simp only [Radial.arm_14]
    exact ((((((((((Tracks.num 2).mul (hw 0)).mul (hd 0)).mul (hd 1)).add ((hhalf.mul (hw 0)).mul (hd 2))).add ((hw 1).mul (hd 7))).add ((hw 2).mul (hd 1))).add (((hw 2).mul (hd 2)).mul hv)).add (((Tracks.num 2).mul (hd 0)).mul (hd 3))).add (hhalf.mul (hd 4)))
  · simp only [Radial.arm_15]
    exact ((((((((Tracks.num 2).mul (hw 0)).mul (hd 0)).add ((hw 1).mul (hd 1))).add (((hw 1).mul (hd 2)).mul hv)).add (hw 2)).add (hd 3)).add ((hd 4).mul hv))
  · simp only [Radial.arm_16]
    exact (((hw 0).add (hw 1)).add (((Tracks.num 2).mul (hw 2)).mul hv))
  · simp only [Radial.arm_17]
    exact (((Tracks.num 2).mul (hw 1)).mul hv)
  · simp only [Radial.arm_24]
    exact (((((hd 0).mul ((hd 3).sq)).add ((hhalf.mul (hd 3)).mul (hd 4))).add ((hquarter.mul ((hd 4).sq)).mul hv)).add (hd 12))
  · simp only [Radial.arm_25]
    exact (((((((((((((Tracks.num 2).mul (hw 0)).mul (hd 0)).mul (hd 3)).add ((hhalf.mul (hw 0)).mul (hd 4))).add ((hw 2).mul (hd 3))).add (((hw 2).mul (hd 4)).mul hv)).add ((hw 3).mul (hd 8))).add ((hw 5).mul (hd 7))).add ((((Tracks.num 2).mul (hd 0)).mul (hd 1)).mul (hd 5))).add ((hhalf.mul (hd 1)).mul (hd 6))).add ((hhalf.mul (hd 2)).mul (hd 5))).add (((hhalf.mul (hd 2)).mul (hd 6)).mul hv))
  · simp only [Radial.arm_26]
    exact ((((((((((((((hw 0).sq).mul (hd 0)).add ((hw 0).mul (hw 2))).add ((hw 1).mul (hd 3))).add (((hw 1).mul (hd 4)).mul hv)).add (((hw 2).sq).mul hv)).add ((((Tracks.num 2).mul (hw 3)).mul (hd 0)).mul (hd 1))).add ((hhalf.mul (hw 3)).mul (hd 2))).add ((hw 4).mul (hd 7))).add ((hw 5).mul (hd 1))).add (((hw 5).mul (hd 2)).mul hv)).add (((Tracks.num 2).mul (hd 0)).mul (hd 5))).add (hhalf.mul (hd 6)))
  · simp only [Radial.arm_27]
    exact (((((((((hw 0).mul (hw 1)).add ((((Tracks.num 2).mul (hw 1)).mul (hw 2)).mul hv)).add (((Tracks.num 2).mul (hw 3)).mul (hd 0))).add ((hw 4).mul (hd 1))).add (((hw 4).mul (hd 2)).mul hv)).add (hw 5)).add (hd 5)).add ((hd 6).mul hv))
  · simp only [Radial.arm_28]
    exact ((((((hw 1).sq).mul hv).add (hw 3)).add (hw 4)).add (((Tracks.num 2).mul (hw 5)).mul hv))
  · simp only [Radial.arm_29]
    exact (((Tracks.num 2).mul (hw 4)).mul hv)
  · simp only [Radial.arm_36]
    exact (((((((hw 6).mul (hd 8)).add ((hw 7).mul (hd 7))).add ((((Tracks.num 2).mul (hd 0)).mul (hd 3)).mul (hd 5))).add ((hhalf.mul (hd 3)).mul (hd 6))).add ((hhalf.mul (hd 4)).mul (hd 5))).add (((hhalf.mul (hd 4)).mul (hd 6)).mul hv))
  · simp only [Radial.arm_37]
    exact ((((((((((((((((((((Tracks.num 2).neg).mul (hw 0)).mul (hw 3)).mul (hd 7)).add (((hw 0).mul (hw 4)).mul (hd 7))).add ((((Tracks.num 2).mul (hw 0)).mul (hd 0)).mul (hd 5))).add ((hhalf.mul (hw 0)).mul (hd 6))).add (((hw 1).mul (hw 3)).mul (hd 7))).add ((hw 2).mul (hd 5))).add (((hw 2).mul (hd 6)).mul hv)).add ((((Tracks.num 2).mul (hw 3)).mul (hd 0)).mul (hd 3))).add ((hhalf.mul (hw 3)).mul (hd 4))).add ((hw 5).mul (hd 3))).add (((hw 5).mul (hd 4)).mul hv)).add ((((Tracks.num 2).mul (hw 6)).mul (hd 0)).mul (hd 1))).add ((hhalf.mul (hw 6)).mul (hd 2))).add ((hw 6).mul (hd 7))).add ((hw 7).mul (hd 1))).add (((hw 7).mul (hd 2)).mul hv))
  · simp only [Radial.arm_38]
    exact (((((((((((((((((((((Tracks.num 2).mul (hw 0)).mul (hw 3)).mul (hd 0)).sub ((((Tracks.num 2).mul (hw 0)).mul (hw 3)).mul (hd 1))).sub (((((Tracks.num 2).mul (hw 0)).mul (hw 3)).mul (hd 2)).mul hv)).add (((hw 0).mul (hw 4)).mul (hd 1))).add ((((hw 0).mul (hw 4)).mul (hd 2)).mul hv)).add ((hw 0).mul (hw 5))).add (((hw 1).mul (hw 3)).mul (hd 1))).add ((((hw 1).mul (hw 3)).mul (hd 2)).mul hv)).add ((hw 1).mul (hd 5))).add (((hw 1).mul (hd 6)).mul hv)).add ((hw 2).mul (hw 3))).add ((((Tracks.num 2).mul (hw 2)).mul (hw 5)).mul hv)).add ((hw 4).mul (hd 3))).add (((hw 4).mul (hd 4)).mul hv)).add (((Tracks.num 2).mul (hw 6)).mul (hd 0))).add ((hw 6).mul (hd 1))).add (((hw 6).mul (hd 2)).mul hv)).add (hw 7))
  · simp only [Radial.arm_39]
    exact ((((((((((Tracks.num 2).neg).mul (hw 0)).mul (hw 3)).add (((Tracks.num 2).mul (hw 0)).mul (hw 4))).add (((Tracks.num 2).mul (hw 1)).mul (hw 3))).add ((((Tracks.num 2).mul (hw 1)).mul (hw 5)).mul hv)).add ((((Tracks.num 2).mul (hw 2)).mul (hw 4)).mul hv)).add ((Tracks.num 2).mul (hw 6))).add (((Tracks.num 2).mul (hw 7)).mul hv))
  · simp only [Radial.arm_40]
    exact (((((((((Tracks.num 4).neg).mul (hw 0)).mul (hw 3)).mul hv).add ((((Tracks.num 2).mul (hw 0)).mul (hw 4)).mul hv)).add ((((Tracks.num 2).mul (hw 1)).mul (hw 3)).mul hv)).add ((((Tracks.num 2).mul (hw 1)).mul (hw 4)).mul hv)).add (((Tracks.num 2).mul (hw 6)).mul hv))
  · simp only [Radial.arm_41]
    exact (Tracks.num 0)

#print axioms tracks_arm
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Jet
