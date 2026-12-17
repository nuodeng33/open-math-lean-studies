module

public import MAISAxisReduction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Scalar optimization for Lemma 7. The ratio K(a)/a is strictly decreasing:
a short positive polynomial certificate replaces the seven sign thresholds. -/
open Set
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section

variable {s a b : ℝ}

def C (s a : ℝ) : ℝ := s*(1-s)/((3 : ℕ) : ℝ) + (1-s)^2/((8 : ℕ) : ℝ) +
    (s*(1-s)/((2 : ℕ) : ℝ) + (1-s)^2/((3 : ℕ) : ℝ))*a + (1-s)^2*(a^2/((4 : ℕ) : ℝ)-a^3/((6 : ℕ) : ℝ)+a^4/((24 : ℕ) : ℝ))
def H (s a : ℝ) : ℝ := variance s + ((2 : ℕ) : ℝ) *(s*(1-s)/((2 : ℕ) : ℝ)+(1-s)^2/((6 : ℕ) : ℝ))*a +
    (s^2+s*(1-s)+(1-s)^2/((2 : ℕ) : ℝ))*a^2+(1-s)*a^3/((3 : ℕ) : ℝ)-(1-s)^2*a^4/((12 : ℕ) : ℝ)
def C' (s a : ℝ) : ℝ := (s*(1-s)/((2 : ℕ) : ℝ) + (1-s)^2/((3 : ℕ) : ℝ)) + (1-s)^2*(a/((2 : ℕ) : ℝ)-a^2/((2 : ℕ) : ℝ)+a^3/((6 : ℕ) : ℝ))
def H' (s a : ℝ) : ℝ := ((2 : ℕ) : ℝ) *(s*(1-s)/((2 : ℕ) : ℝ)+(1-s)^2/((6 : ℕ) : ℝ)) +
    ((2 : ℕ) : ℝ) *(s^2+s*(1-s)+(1-s)^2/((2 : ℕ) : ℝ))*a+(1-s)*a^2-(1-s)^2*a^3/((3 : ℕ) : ℝ)
def C'' (s a : ℝ) : ℝ := (1-s)^2*(1/2-a+a^2/2)
def H'' (s a : ℝ) : ℝ := 2*(s^2+s*(1-s)+(1-s)^2/2) + 2*(1-s)*a-(1-s)^2*a^2
def K (s a : ℝ) : ℝ := ((2 : ℕ) : ℝ) *C' s a*H s a-C s a*H' s a
def K' (s a : ℝ) : ℝ := 2*C'' s a*H s a+C' s a*H' s a-C s a*H'' s a
def gain (s a : ℝ) : ℝ := C s a ^ 2 / H s a

theorem C_pos (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Icc (0:ℝ) 1) : 0 < C s a := by
  have hq := sub_pos.mpr hs'
  have ha₀ := ha.1
  have h₁ := sub_nonneg.mpr ha.2
  simp only [C, Nat.cast_ofNat]
  rw [show a^2/4-a^3/6+a^4/24 = a^2/12 + a^2*(1-a)/6 + a^4/24 by ring]
  positivity

theorem H_pos (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Icc (0:ℝ) 1) : 0 < H s a := by
  have hq := sub_pos.mpr hs'
  have ha₀ := ha.1
  have h₁ := sub_nonneg.mpr ha.2
  simp only [H, variance, Nat.cast_ofNat]
  rw [add_sub_assoc, show (1-s)*a^3/3-(1-s)^2*a^4/12 =
        (1-s)*a^3*(3+(1-a)+s*a)/12 by ring]
  positivity

theorem dC (s x : ℝ) : HasDerivAt (C s) (C' s x) x := by
  have h := hasDerivAt_id' x
  unfold C C'
  convert (((h.const_mul (s*(1-s)/2 + (1-s)^2/3)).const_add (s*(1-s)/3 + (1-s)^2/8)).add
    (((((h.pow 2).div_const 4).sub ((h.pow 3).div_const 6)).add
      ((h.pow 4).div_const 24)).const_mul ((1-s)^2))) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

theorem dH (s x : ℝ) : HasDerivAt (H s) (H' s x) x := by
  have h := hasDerivAt_id' x
  unfold H H'
  convert (((((h.const_mul (2*(s*(1-s)/2+(1-s)^2/6))).const_add (variance s)).add
    ((h.pow 2).const_mul (s^2+s*(1-s)+(1-s)^2/2))).add
    (((h.pow 3).const_mul (1-s)).div_const 3)).sub
    (((h.pow 4).const_mul ((1-s)^2)).div_const 12)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

theorem dC' (s x : ℝ) : HasDerivAt (C' s) (C'' s x) x := by
  have h := hasDerivAt_id' x
  unfold C' C''
  convert (((((h.div_const 2).sub ((h.pow 2).div_const 2)).add
    ((h.pow 3).div_const 6)).const_mul ((1-s)^2)).const_add (s*(1-s)/2 + (1-s)^2/3)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

theorem dH' (s x : ℝ) : HasDerivAt (H' s) (H'' s x) x := by
  have h := hasDerivAt_id' x
  unfold H' H''
  convert ((((h.const_mul (2*(s^2+s*(1-s)+(1-s)^2/2))).const_add
    (2*(s*(1-s)/2+(1-s)^2/6))).add ((h.pow 2).const_mul (1-s))).sub
    (((h.pow 3).const_mul ((1-s)^2)).div_const 3)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

theorem dK (s x : ℝ) : HasDerivAt (K s) (K' s x) x := by
  unfold K K'
  convert (((dC' s x).const_mul 2).mul (dH s x)).sub ((dC s x).mul (dH' s x)) using 1
  ring

set_option maxHeartbeats 1000000 in
theorem K_slope (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < K s a - a*K' s a := by
  have hq := sub_pos.mpr hs'
  have ha₀ := ha.1
  have h₁ := sub_pos.mpr ha.2
  let z := 1 - a
  have hz : 0 < z := h₁
  have he : K s a - a*K' s a = (1-s)^2/72 *
      ((1-s)^2*(12*a^7 + 84*a^6*z + 126*a^5*z^2 + 66*a^4*z^3 + 30*a^3*z^4 +
        18*a^2*z^5 + 7*a*z^6 + z^7) +
       s*(1-s)*(60*a^6 + 276*a^5*z + 306*a^4*z^2 + 168*a^3*z^3 +
        78*a^2*z^4 + 30*a*z^5 + 5*z^6) +
       24*s^2*a^2*(2*a^3 + 5*a^2*z + a*z^2 + z^3)) := by
    unfold K K' H H' H'' C C' C'' variance z
    ring
  rw [he]
  positivity

theorem K_div_antitone (hs : 0 < s) (hs' : s < 1) :
    StrictAntiOn (fun x => K s x / x) (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact (show Continuous (K s) from continuous_iff_continuousAt.mpr
      (fun x => (dK s x).continuousAt)).continuousOn.div continuousOn_id
      (fun x hx => hx.1.ne')
  intro a ha
  rw [interior_Ioo] at ha
  change deriv (K s / fun x : ℝ => x) a < 0
  rw [((dK s a).div (hasDerivAt_id' a) ha.1.ne').deriv]
  exact div_neg_of_neg_of_pos (by linarith [K_slope hs hs' ha]) (sq_pos_of_pos ha.1)

theorem unique_root (hs : 0 < s) (hs' : s < 1) :
    ∃! a, a ∈ Ioo (0:ℝ) 1 ∧ K s a = 0 := by
  have hq := sub_pos.mpr hs'
  have h₀ : 0 < K s 0 := by
    rw [show K s 0 = (1-s)^3*(4*s+1)/72 by unfold K H H' C C' variance; ring]
    positivity
  have h₁ : K s 1 < 0 := by
    rw [show K s 1 = -(s*(1-s)*(3*s+1)/6) by unfold K H H' C C' variance; ring]
    exact neg_neg_of_pos (by positivity)
  have hc : Continuous (K s) := continuous_iff_continuousAt.mpr (fun x => (dK s x).continuousAt)
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn ⟨h₁,h₀⟩
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact (K_div_antitone hs hs').injOn hy hx (by simp [he,hy'])

theorem dgain (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Icc (0:ℝ) 1) :
    HasDerivAt (gain s) (C s a * K s a / H s a ^ 2) a := by
  unfold gain K
  convert ((dC s a).pow 2).div (dH s a) (H_pos hs hs' ha).ne' using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  ring

theorem max_gain (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hk : K s a = 0) (hb : b ∈ Icc (0:ℝ) 1) (hne : b ≠ a) : gain s b < gain s a := by
  have hc : ContinuousOn (gain s) (Icc 0 1) :=
    fun x hx => (dgain hs hs' hx).continuousAt.continuousWithinAt
  have hm := K_div_antitone hs hs'
  rcases lt_or_gt_of_ne hne with h|h
  · have hsub : Icc 0 a ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ha.2.le
    have hmono : StrictMonoOn (gain s) (Icc 0 a) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono hsub)
      intro x hx
      rw [interior_Icc] at hx
      have hxi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans ha.2⟩
      have hxc := Ioo_subset_Icc_self hxi
      have hkx := hm hxi ha hx.2
      simp only [hk,zero_div] at hkx
      have hpos := (lt_div_iff₀ hx.1).mp hkx
      rw [zero_mul] at hpos
      rw [(dgain hs hs' hxc).deriv]
      exact div_pos (mul_pos (C_pos hs hs' hxc) hpos) (sq_pos_of_pos (H_pos hs hs' hxc))
    exact hmono ⟨hb.1,h.le⟩ ⟨ha.1.le,le_rfl⟩ h
  · have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left ha.1.le
    have hmono : StrictAntiOn (gain s) (Icc a 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hsub)
      intro x hx
      rw [interior_Icc] at hx
      have hxi : x ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans hx.1,hx.2⟩
      have hxc := Ioo_subset_Icc_self hxi
      have hkx := hm ha hxi hx.1
      simp only [hk,zero_div] at hkx
      have hneg := (div_lt_iff₀ hxi.1).mp hkx
      rw [zero_mul] at hneg
      rw [(dgain hs hs' hxc).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (C_pos hs hs' hxc) hneg)
        (sq_pos_of_pos (H_pos hs hs' hxc))
    exact hmono ⟨le_rfl,ha.2.le⟩ ⟨h.le,hb.2⟩ h

#print axioms unique_root
#print axioms max_gain

end
end MAIS.AlignmentFrontier.Tied.Pair
