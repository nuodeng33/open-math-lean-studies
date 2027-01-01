module

public import LogRank.FrostRankPrice
public import LogRank.FrostStage

/-! The uniform list of principal directions contradicts rank descent at one of its required powers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

theorem impossible (hs : Scale d e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    (C : Frost.Witness Q d t V) : False := by
  have : Nonempty V := hV.coe_sort
  obtain ⟨b,ht,h⟩ := hs
  have hb := (power_ge h).trans_eq ht.symm
  have hR := raise_base h hb
  have hn := hR.pos
  have hp : (0:ℝ) < r := (C.mass_pos (Classical.choice hV.coe_sort)).trans_le hm
  have hk : 0 < MatchScale.height d (e*(8*d)+2*d*(8*d)) := Nat.mul_pos (long d) (by omega)
  let p := d*(t^d)^2
  have hi := C.sketch (by positivity) hm (length d*p)
  have hsize : p ≤ length d*p := Nat.le_mul_of_pos_left _ (long d)
  have hi' := hi.enlarge
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^p)
      (pow_le_pow_right₀ (by norm_num) hsize))
  obtain ⟨j,hj,hbad⟩ := missing (v := C.v) (w := C.w) C.left C.right h hk
    ((slots h).trans (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb d) 2)))
    (by unfold rankPrice; positivity) hi' (sketch_price h ht hr)
  apply hbad
  rw [replication,Nat.mul_assoc]
  exact Frost.detector_stage C hQ h ht (Nat.le_mul_of_pos_right _ (by positivity))
    (upper hR hj)

end LogRank.Frost
