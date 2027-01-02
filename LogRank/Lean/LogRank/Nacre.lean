module

public import LogRank.NacreDescent
public import LogRank.NacreIndependent
public import LogRank.QuartzFit

/-! The matched and independent bounds give the test ruled out by rank descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d q e t r : ℕ}
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

theorem impossible (hs : Scale d q e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    (C : Frost.Witness Q d t V) (hC : Lumen.Fast C q) : False := by
  obtain ⟨u,a,hu,hut,hl,hR,ha₀,ha,hbad⟩ := missing_stage hs hr hV hm C
  have ht := hs.room.pos
  have hd : d ≤ 8*d*u := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
    (Nat.le_mul_of_pos_right _ hu)
  obtain ⟨P,hP⟩ := Quartz.smooth_exists ht Q d (8*d*u) a
  have h₁ (i) : en (mono (C.v i) (length d*(d*a))) = 1 := by
    rw [en_mono,show en (C.v i) = 1 from C.left i,one_pow]
  have h₂ (i) : en (mono (C.w i) (length d*(d*a))) = 1 := by
    rw [en_mono,show en (C.w i) = 1 from C.right i,one_pow]
  apply hbad
  exact cross_recovery h₁ h₂ (by unfold Frost.slack; positivity)
    (Quartz.paired_fit C hQ hs.room hd hl ha₀ hP)
    (independent C hC hQ hs hR rfl rfl hl hut hP
      (lt_of_lt_of_le (by positivity) ha₀) ha)

theorem excludes (hs : Scale d q e t) (hr : r ≤ t^e) :
    Lumen.Excludes r d q t := by
  intro H L Z Y _ _ _ Q V hV hQ hm C hC
  exact impossible hs hr hV hQ hm C hC

end LogRank.Nacre
