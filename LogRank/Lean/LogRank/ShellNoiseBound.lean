module

public import LogRank.ShellNoiseRoots
public import LogRank.SymmetricPrediction

/-! Convert a relative squared error into a lower bound on the trace affinity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Matrix Angle Real

private theorem numerical {g t w ε : ℝ}
    (he : 0 ≤ ε) (he' : ε < 1) (ht : 0 ≤ t)
    (hgt : g ≤ t) (hh : t^2 + 1 - 2*g ≤ ε^2) (hc : g^2 ≤ w*t) :
    (1-ε)*√(1-ε) ≤ w ∧ (ε ≤ 1/2 → 1-ε ≤ w) := by
  have hb : 0 < 1-ε := sub_pos.mpr he'
  have hbt : 1-ε ≤ t := by
    have h : 1-t ≤ ε := le_of_sq_le_sq (by linarith only [hh, hgt]) he
    linarith only [h]
  have hbg : 1-ε ≤ g := by
    linarith only [pow_le_pow_left₀ hb.le hbt 2, hh]
  have ht' := hb.trans_le hbt
  constructor
  · have hl : √(1-ε)*t ≤ g := by
      have ha : ε^2 ≤ ε := by nlinarith only [he, he']
      linarith only [hh, ha, sq_nonneg (t-√(1-ε)), Real.sq_sqrt hb.le]
    apply (mul_le_mul_iff_left₀ ht').mp
    rw [mul_assoc]
    exact (mul_le_mul hbg hl (mul_nonneg (sqrt_nonneg _) ht)
      (hb.le.trans hbg)).trans (by rw [← sq]; exact hc)
  intro hhalf
  apply (mul_le_mul_iff_left₀ ht').mp
  have hne : ε ≤ t := by linarith only [hhalf, hbt]
  have hx : 0 ≤ (t - (1-ε)) * (t - ε) :=
    mul_nonneg (sub_nonneg.mpr hbt) (sub_nonneg.mpr hne)
  have hy : t + (1-ε) ≤ 2*g := by linarith only [hh, hx]
  linarith only [sq_nonneg (g-(1-ε)), mul_le_mul_of_nonneg_left hy hb.le, hc]

variable {X I : Type} [Fintype X] [Fintype I] {B C : Matrix X X ℝ}

theorem affinity_noise (U V : Matrix X I ℝ) (hb : B.PosSemidef)
    (hs : B * B = U * Uᵀ) (hc : C.PosSemidef)
    (ht : (C * C - V * Vᵀ).PosSemidef)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (herr : mass (V-U) ≤ ε^2 * mass U) :
    (1-ε)*√(1-ε)*mass U ≤ (C * B).trace ∧
      (ε ≤ 1/2 → (1-ε)*mass U ≤ (C * B).trace) := by
  rcases (mass_nn U).eq_or_lt with hz | hn
  · rw [← hz, mul_zero, mul_zero]
    exact ⟨trace_mixed hc hb, fun _ => trace_mixed hc hb⟩
  let t := √(mass V / mass U)
  let g := (V * Uᵀ).trace / mass U
  let w := (C * B).trace / mass U
  have ht' : 0 ≤ t := sqrt_nonneg _
  have hv : t^2 = mass V / mass U := Real.sq_sqrt (div_nonneg (mass_nn _) hn.le)
  have hsqrt : √(mass U * mass V) = mass U * t := by
    rw [← Real.sqrt_sq (mul_nonneg hn.le ht'), mul_pow, hv]
    congr 1
    field_simp
  have hgt : g ≤ t := by
    apply le_of_sq_le_sq _ ht'
    rw [hv]
    dsimp only [g]
    rw [div_pow, sq (mass U), ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ hn).mpr (trace_cauchy V U)) hn.le
  have hh : t^2 + 1 - 2*g ≤ ε^2 := by
    rw [mass_diff] at herr
    rw [hv]
    dsimp only [g]
    field_simp
    linarith only [herr]
  have hw : g^2 ≤ w*t := by
    have ha := affinity_dominate U V hb hs hc ht
    rw [hsqrt] at ha
    dsimp only [g,w]
    field_simp
    linarith only [ha]
  obtain ⟨h₁,h₂⟩ := numerical he he' ht' hgt hh hw
  exact ⟨(le_div_iff₀ hn).mp h₁,fun h => (le_div_iff₀ hn).mp (h₂ h)⟩

end LogRank.Shell
