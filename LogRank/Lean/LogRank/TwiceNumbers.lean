module

public import LogRank.TwiceBase

/-! Integer powers for the three steps of the two-slot estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

theorem scale_root {k d : ℕ} {L R ε : ℝ}
    (hk : 6 ≤ k) (hk' : k ≤ 11) (hl : 2*(k:ℝ) ≤ L)
    (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε) (he' : ε ≤ 1) (hr : 1 ≤ R)
    (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2*(R^(2*k+1))^2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ε = r^300 ∧ (L*R)⁻¹ ≤ r^40/12 := by
  let r := ε ^ (((300:ℕ):ℝ)⁻¹)
  have hpos : 0 < r := Real.rpow_pos_of_pos he _
  have hpow : r^300 = ε := Real.rpow_inv_natCast_pow he.le (by decide)
  have hone : r ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 300 ≠ 0) zero_le_one
    rwa [hpow, one_pow]
  have hK : 12 ≤ 2*(k:ℝ) := by exact_mod_cast (show 12 ≤ 2*k by omega)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) (hK.trans hl)
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hx : 12 / L ≤ r^27 := by
    apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
    rw [← pow_mul]
    calc
      _ ≤ (2*(k:ℝ)/L)^11 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hK hL.le) _
      _ ≤ (2*(k:ℝ)/L)^k :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hL).mpr hl) hk'
      _ ≤ ε := ht
      _ = r^300 := hpow.symm
      _ ≤ _ := pow_le_pow_of_le_one hpos.le hone (by decide)
  have hy : R⁻¹ ≤ r^13 := by
    have hbase : (R⁻¹)^(2*k+1) ≤ ε := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [one_pow, mul_pow]
      exact (le_add_of_nonneg_left (by positivity : 0 ≤ ((d+d:ℕ):ℝ))).trans hs
    apply le_of_pow_le_pow_left₀ (by decide : 23 ≠ 0) (by positivity)
    rw [← pow_mul]
    calc
      _ ≤ (R⁻¹)^(2*k+1) :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hr) (by omega)
      _ ≤ ε := hbase
      _ = r^300 := hpow.symm
      _ ≤ _ := pow_le_pow_of_le_one hpos.le hone (by decide)
  refine ⟨r, hpos, hone, hpow.symm, ?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 12), mul_inv]
  calc
    _ = 12 / L * R⁻¹ := by ring
    _ ≤ r^27 * r^13 := mul_le_mul hx hy (by positivity) (by positivity)
    _ = r^40 := (pow_add r 27 13).symm

theorem price_step {r δ X B : ℝ} {a b : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ δ) (hδ : δ ≤ r^40/12)
    (ha : 40 ≤ a) (hb : a+80 = 2*b) (hc : b ≤ 75)
    (hB : 0 ≤ B) (hB' : B ≤ r^a) (hε : r^300 ≤ (1/12:ℝ)^4)
    (h : 2*X^2 ≤ 3*r^300 + 80*δ^2*B + 400*δ^4) : |X| ≤ r^b := by
  have hroot : r^150 ≤ (1/12:ℝ)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul, ← pow_mul]
    exact hε
  have h₁ : r^300 ≤ r^(2*b) * (1/12:ℝ)^2 := by
    rw [show 300 = 150 + 150 by decide, pow_add]
    exact mul_le_mul (pow_le_pow_of_le_one hr.le hr' (by omega)) hroot
      (by positivity) (by positivity)
  have h₂ : δ^2 * B ≤ r^(2*b) / 12^2 := by
    calc
      _ ≤ (r^40/12)^2 * r^a :=
        mul_le_mul (pow_le_pow_left₀ ht hδ 2) hB' hB (by positivity)
      _ = _ := by
        rw [div_pow, ← pow_mul, div_mul_eq_mul_div, mul_comm, ← pow_add,
          show a+40*2 = 2*b by omega]
  have h₃ : δ^4 ≤ r^(2*b) / 12^4 := by
    refine (pow_le_pow_left₀ ht hδ 4).trans ?_
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hr.le hr' (by omega))
      (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs, ← pow_mul, Nat.mul_comm b 2]
  linarith only [h, h₁, h₂, h₃, pow_nonneg hr.le (2*b)]

end LogRank.PairTest
