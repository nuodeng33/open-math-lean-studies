import QuadricSplitVolume

namespace QuadricSplit

variable {R : Type*} [Ring R] {ι x y z : R}

theorem volume_anti {L : List R} (hi : ScalarI ι) (f : Frame L) (m : z ∈ L) :
    Anti z (volume ι L) := by
  induction L using List.twoStepInduction with
  | nil => contradiction
  | singleton _ => exact False.elim f
  | cons_cons x y l ih _ =>
    rw [Frame] at f
    rw [volume]
    simp only [List.mem_cons] at m
    rcases m with rfl | rfl | m'
    · exact anti_right (plane_both hi f.1).1 (normal_volume hi f.2.2.2 f.2.1)
    · exact anti_right (plane_both hi f.1).2 (normal_volume hi f.2.2.2 f.2.2.1)
    · exact anti_left
        (plane_commute hi (flip_anti (f.2.1 z m')) (flip_anti (f.2.2.1 z m')))
        (ih f.2.2.2 m')

variable {L : List R}

def residue (ι z : R) (L : List R) := volume ι L * z

theorem residue_commutes (hi : ScalarI ι) (f : Frame L) (h : Normal z L) :
    ∀ w ∈ z::L, Commute w (residue ι z L) := by
  intro w m
  simp only [List.mem_cons] at m
  rcases m with rfl | mw
  · exact (normal_volume hi f h).mul_right (Commute.refl _)
  · exact anti_mul (volume_anti hi f mw) (flip_anti (h w mw))

theorem residue_reconstruct (hi : ScalarI ι) (f : Frame L) :
    volume ι L * residue ι z L = z := by
  rw [residue,←mul_assoc,volume_square hi f,one_mul]

theorem residue_square (hi : ScalarI ι) (f : Frame L) (h : Normal z L) :
    residue ι z L * residue ι z L = z*z := by
  unfold residue
  rw [←mul_assoc,mul_assoc _ z (volume ι L),(normal_volume hi f h).eq,
      ←mul_assoc,volume_square hi f,one_mul]

theorem residue_root (hi : ScalarI ι) (f : Frame L) (h : Normal z L)
    (hsq : z*z=1) : residue ι z L * residue ι z L = 1 :=
  (residue_square hi f h).trans hsq

end QuadricSplit
