module

public import LogRank.MatchScaleDescent
public import LogRank.MatchScaleSketch

/-! The length factor can be paid at every sufficiently large
base for log rank small relative to the square of the log base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}


theorem rank_bound (hR : Room d e t) (hr : r ≤ t^e) :
    rankPrice r (t^d) ^ length d ≤ (t:ℝ)^(9*height d e) := by
  have ht := hR.real
  have hb : (r:ℝ)^2 ≤ ((t:ℝ)^e)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
  have ha : rankPrice r (t^d) ≤ (t:ℝ)^(2*e+4*d+2) := by
    rw [rankPrice,Nat.cast_pow]
    have hu : (2:ℝ) ≤ (t:ℝ)^2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) ht 2]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul hu hb (by positivity) (by positivity)) (by positivity : 0 ≤ ((t:ℝ)^d)^4)).trans_eq ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  apply (pow_le_pow_left₀ (by unfold rankPrice; positivity) ha _).trans
  rw [← pow_mul,Nat.mul_comm _ (length d)]
  exact pow_le_pow_right₀ (by linarith only [ht]) (show height d e ≤ 9*height d e by omega)

theorem slots (hR : Room d e t) : 5*height d e + 3 ≤ d*(t^d)^2 := by
  have h₀ : height d e ≤ t := Nat.lt_two_pow_self.le.trans hR.depth
  have ht : t ≤ (t^d)^2 := (Nat.le_self_pow (by have := hR.order;omega) t).trans
    (Nat.le_self_pow (by decide) _)
  have hh := Nat.mul_le_mul hR.order ht
  have := hR.large
  omega

theorem upper (hR : Room d e t) {j : ℕ} (hj : j < height d e) :
    (((t^d)^2 * 2^j:ℕ):ℝ) ≤ (t:ℝ)^(2*d+1) := by
  have hb := (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le).trans hR.depth
  have hh := Nat.mul_le_mul_left ((t^d)^2) hb
  rw [pow_succ (t:ℝ),Nat.mul_comm 2 d,pow_mul]
  exact_mod_cast hh

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

theorem impossible (hR : Room d e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    (C : Witness Q d t V) : False := by
  have : Nonempty V := hV.coe_sort
  have hn := hR.pos
  have hp : (0:ℝ) < r := (C.mass_pos (Classical.choice hV.coe_sort)).trans_le hm
  have hk : 0 < height d e := Nat.mul_pos (long d) (by omega)
  let p := d*(t^d)^2
  have hi := C.sketch (by positivity) hm (length d*p)
  have hsize : p ≤ length d*p := Nat.le_mul_of_pos_left _ (long d)
  have hi' := hi.enlarge
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^p)
      (pow_le_pow_right₀ (by norm_num) hsize))
  obtain ⟨j,hj,hbad⟩ := missing (v := C.v) (w := C.w) C.left C.right hR hk
    (slots hR) (by unfold rankPrice; positivity) hi' (rank_bound hR hr)
  apply hbad
  rw [replication,Nat.mul_assoc]
  exact detector_stage C hQ hR (by positivity) (Nat.le_mul_of_pos_right _ (by positivity))
    (upper hR hj)

end LogRank.MatchScale
