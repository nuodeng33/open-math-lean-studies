import MovingRank

noncomputable section

namespace MovingSource

open Module Filter Topology

def slope (c : ℂ) (s : ℝ) : ℂ :=
  2*(s:ℂ)*Complex.I / (1-c*(s:ℂ)*Complex.I)

theorem slope_law (c : ℂ) (hc : star c=c) (s : ℝ)
    (hd : 1-c*(s:ℂ)*Complex.I ≠0) :
    star (slope c s) + slope c s + star (slope c s)*slope c s*c=0 := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  have hs : star (s:ℂ)=(s:ℂ) := Complex.conj_ofReal s
  have hn : star (1-c*(s:ℂ)*Complex.I) ≠0 := star_ne_zero.mpr hd
  have hnum : star (2*(s:ℂ)*Complex.I) = -(2*(s:ℂ)*Complex.I) := by
    simp only [star_mul,hi,hs,star_ofNat]
    ring
  have hden : star (1-c*(s:ℂ)*Complex.I) = 1+c*(s:ℂ)*Complex.I := by
    simp only [star_sub,star_one,star_mul,hi,hs,hc]
    ring
  rw [hden] at hn
  unfold slope
  rw [star_div₀,hnum,hden]
  apply (mul_left_cancel₀ (mul_ne_zero hd hn))
  rw [mul_zero]
  generalize ha : 1-c*(s:ℂ)*Complex.I = a at *
  generalize hb : 1+c*(s:ℂ)*Complex.I = b at *
  have he : b-a=c*(2*(s:ℂ)*Complex.I) := by rw [← ha,← hb]; ring
  rw [mul_add, mul_add]
  have q := mul_div_cancel₀ (-(2*(s:ℂ)*Complex.I)) hn
  have h := mul_div_cancel₀ (2*(s:ℂ)*Complex.I) hd
  linear_combination (2*(s:ℂ)*Complex.I)*he + a*q + b*h +
    (a*((2*(s:ℂ)*Complex.I)/a)*c)*q -
    ((2*(s:ℂ)*Complex.I)*c)*h

set_option maxHeartbeats 600000 in
theorem circle_meet {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), P t)
    (c : ℂ) (hc : star c=c) :
    ∃ t : ℂ, P t ∧ star t+t+star t*t*c=0 := by
  have cd : Continuous (fun s : ℝ => 1-c*(s:ℂ)*Complex.I) := by fun_prop
  have hd : ∀ᶠ (s:ℝ) in 𝓝 (0:ℝ), 1-c*(s:ℂ)*Complex.I ≠ 0 :=
    (cd.tendsto 0).eventually (eventually_ne_nhds (b:=(0:ℂ)) (by simp))
  have ht : Tendsto (slope c) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    have cn : ContinuousAt (slope c) 0 := by
      unfold slope
      apply ContinuousAt.div (by fun_prop) cd.continuousAt
      simp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · rw [← show slope c 0=0 by simp [slope]]
      exact cn.continuousWithinAt
    · filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hn
      change slope c s≠0
      have hz : s≠0 := hn
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by simpa using hz))
        Complex.I_ne_zero) hs
  obtain ⟨s,hs,hd'⟩ := ((ht.eventually h).and (hd.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,hs,slope_law c hc s hd'⟩

end MovingSource
