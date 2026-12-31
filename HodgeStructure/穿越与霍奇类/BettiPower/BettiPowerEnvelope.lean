import BettiPowerCount

noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)

abbrev dim (I : Type*) [Fintype I] : ℝ := (Fintype.card I : ℝ)

def clipped (z : ℤ) := log (max 1 |(z : ℝ)|)

def Budget (q : I → ℤ) (t : ℝ) (v : ℝ) : Prop := ∀ i, |(q i : ℝ)| ≤ exp (v*t)

def Strong (F : J → I → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ,
    ∀ (q : I → ℤ), q ≠ 0 → ∀ p : J → ℤ,
      exp (-C - (1 + η) * ∑ i, clipped (q i)) ≤ ∏ j, |gap F q p j|

theorem floor_error {u y : ℝ} (hu : 0 ≤ u)
    (hy : (⌊exp u⌋₊ : ℝ) * |y| < 1) : |y| < exp (1-u) := by
  let m := (⌊exp u⌋₊ : ℝ)
  have he : 1 ≤ exp u := one_le_exp_iff.mpr hu
  have hm : (1:ℝ) ≤ m := by
    have k : 1 ≤ ⌊exp u⌋₊ := Nat.le_floor (by simpa using he)
    unfold m
    exact_mod_cast k
  have hb : exp u ≤ 2 * m := by
    have h : exp u < m + 1 := Nat.lt_floor_add_one _
    linarith
  rw [exp_sub,lt_div_iff₀ (exp_pos u)]
  have hk : exp u * |y| ≤ 2 * m * |y| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  change m * |y| < 1 at hy
  linarith [add_one_le_exp 1]

theorem small [Nonempty I] (t : ℝ) (ht : 0 ≤ t) :
    ∃ (q : I → ℤ), q ≠ 0 ∧ Budget q t (dim J) ∧
      ∃ p : J → ℤ, ∀ j, |gap F q p j| < exp (1-dim I*t) := by
  have ht' : 0 ≤ dim I*t := mul_nonneg (Nat.cast_nonneg _) ht
  have hm : 1 ≤ ⌊exp (dim I*t)⌋₊ := Nat.le_floor (by simpa using one_le_exp_iff.mpr ht')
  obtain ⟨q,hq,hb,p,hp⟩ := boxes F (Nat.succ_le_iff.mp hm)
    (strict_count (v:=Fintype.card J) Fintype.card_pos t)
  exact ⟨q,hq,fun i => (hb i).trans (Nat.floor_le (exp_pos _).le),p,
    fun j => floor_error ht' (hp j)⟩

omit [Fintype I] in
theorem cap_bound {q : I → ℤ} {t v : ℝ} (h : Budget q t v) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (i : I) : clipped (q i) ≤ v*t := by
  rw [clipped,← exp_le_exp,exp_log (by positivity)]
  exact max_le (one_le_exp_iff.mpr (mul_nonneg hv ht)) (h i)

theorem large_coord {z : ℤ} {u : ℝ} (h : u < clipped z) (hu : 0 ≤ u) :
    exp u < |(z : ℝ)| := by
  rw [clipped,← exp_lt_exp,exp_log (by positivity)] at h
  exact (lt_max_iff.mp h).resolve_left (not_lt.mpr (one_le_exp_iff.mpr hu))

end BettiPower
