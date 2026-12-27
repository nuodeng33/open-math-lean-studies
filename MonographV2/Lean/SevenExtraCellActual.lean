import SevenRadiiRounding
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

/-- The actual integer `extra` comparison is the conservative two-power test
at the upper t endpoint and lower k endpoint of the original larger region. -/
theorem sevenExtra_cell_endpoints (n k : ℕ) (h : extra n k = true) :
    (((A:ℝ)*n/B)^7 ≤ (((Cn:ℝ)*k/Cd)^3)) ∧
    (((A:ℝ)*n/B)^8/22 ≤ (((Cn:ℝ)*k/Cd)^4)) := by
  have hi : (Cn*k)^3*B^7 ≥ Cd^3*(A*n)^7 ∧
      22*(Cn*k)^4*B^8 ≥ Cd^4*(A*n)^8 := by
    unfold extra at h
    exact of_decide_eq_true h
  have h1 : (Cd:ℝ)^3*((A:ℝ)*n)^7 ≤ ((Cn:ℝ)*k)^3*(B:ℝ)^7 := by exact_mod_cast hi.1
  have h2 : (Cd:ℝ)^4*((A:ℝ)*n)^8 ≤ 22*((Cn:ℝ)*k)^4*(B:ℝ)^8 := by exact_mod_cast hi.2
  have hB : 0<(B:ℝ) := by norm_num [B]
  have hCd : 0<(Cd:ℝ) := by norm_num [Cd]
  constructor
  · rw [div_pow,div_pow]
    apply (div_le_div_iff₀ (pow_pos hB _) (pow_pos hCd _)).mpr
    simpa [mul_comm] using h1
  · rw [div_pow,div_pow,div_div]
    apply (div_le_div_iff₀ (mul_pos (pow_pos hB _) (by norm_num)) (pow_pos hCd _)).mpr
    linarith only [h2, show ((A:ℝ)*n)^8*(Cd:ℝ)^4 = (Cd:ℝ)^4*((A:ℝ)*n)^8 by ring,
      show ((Cn:ℝ)*k)^4*((B:ℝ)^8*22) = 22*((Cn:ℝ)*k)^4*(B:ℝ)^8 by ring]

/-- Original cell interior, including every q∈[0,1], inherits the extra tests.
Using q=1 at the lower k endpoint is conservative, not a sample check. -/
theorem sevenExtra_cell_sound (n k : ℕ) (t q κ : ℝ)
    (h : extra n k = true) (ht0 : 0≤t) (ht : t≤(A:ℝ)*n/B)
    (_hq0 : 0≤q) (hq : q≤1) (hk : (k:ℝ)/2880≤κ) :
    t^7≤((1123/100:ℝ)*κ)^3 ∧ q*t^8/22≤((1123/100:ℝ)*κ)^4 := by
  have hh:=sevenExtra_cell_endpoints n k h
  have hleft : 0≤(Cn:ℝ)*k/Cd := by positivity
  have heq : (Cn:ℝ)*k/Cd=(1123/100:ℝ)*((k:ℝ)/2880) := by norm_num [Cn,Cd];ring
  have hright : (Cn:ℝ)*k/Cd≤(1123/100:ℝ)*κ := by rw [heq];gcongr
  constructor
  · exact (pow_le_pow_left₀ ht0 ht 7).trans (hh.1.trans (pow_le_pow_left₀ hleft hright 3))
  · have hm : q*t^8≤t^8 := by nlinarith [mul_le_mul_of_nonneg_right hq (pow_nonneg ht0 8)]
    exact ((div_le_div_of_nonneg_right hm (by norm_num)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 ht 8) (by norm_num))).trans
      (hh.2.trans (pow_le_pow_left₀ hleft hright 4))

#print axioms sevenExtra_cell_endpoints
#print axioms sevenExtra_cell_sound
end
end ChapterSixVolume
