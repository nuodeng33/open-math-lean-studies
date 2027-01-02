module

public import LogRank.NacreSizes

/-! A missing test at an admissible amplification, using the price of the original sketch. -/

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

theorem missing_stage (hs : Scale d q e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hm : Angle.mass Q ≤ r) (C : Frost.Witness Q d t V) :
    ∃ u a : ℕ, 0 < u ∧ q*u ≤ t ∧ 256*(8*d*u) ≤ length d ∧
      Room d (e/(q*u)+1) (t^(q*u)) ∧ (t^d)^2 ≤ a ∧ a ≤ t^(2*(d+q)) ∧
      ¬MatchScale.Test C.v C.w d (t^(q*u)) (d*a) := by
  have : Nonempty V := hV.coe_sort
  obtain ⟨u,hu,hut,hl,hh⟩ := hs.ample
  have hR := descent_room hs hu hh
  have hn := hs.room.pos
  have hq := hs.lower
  have htb : t ≤ t^(q*u) := Nat.le_self_pow (by positivity) _
  have hmass : (0:ℝ) < r := (C.mass_pos (Classical.choice hV.coe_sort)).trans_le hm
  have hk : 0 < MatchScale.height d (e/(q*u)+1) := Nat.mul_pos (long d) (by omega)
  let p := d*(t^d)^2
  have hi := C.sketch (by positivity) hm (length d*p)
  have hsize : p ≤ length d*p := Nat.le_mul_of_pos_left _ (long d)
  have hi' := hi.enlarge
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^p)
      (pow_le_pow_right₀ (by norm_num) hsize))
  obtain ⟨j,hj,hbad⟩ := missing (v := C.v) (w := C.w) C.left C.right hR hk
    (slots hs hh) (by unfold rankPrice; positivity) hi'
    (sketch_price hR htb (rank_step hn hq hu hr))
  refine ⟨u, (t^d)^2 * 2^j, hu,hut,hl,hR,
    Nat.le_mul_of_pos_right _ (by positivity),upper hn hh hj,?_⟩
  rw [replication,Nat.mul_assoc d ((t^d)^2) (2^j)] at hbad
  exact hbad

end LogRank.Nacre
