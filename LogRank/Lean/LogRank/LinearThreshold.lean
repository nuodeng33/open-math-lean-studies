module

public import LogRank.Growth

/-! The rank decrease allowed at inverse-linear precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

def linearRadius (r : ℕ) : ℝ := 1 / (4*((r:ℝ)+1))

def trimmedRank (r : ℕ) := r - (r-2) / (4*height r) - 1

theorem linearRadius_pos (r : ℕ) : 0 < linearRadius r := by unfold linearRadius; positivity

theorem height_two {r : ℕ} (hr : 2 ≤ r) : 2 ≤ height r :=
  (show 2 ≤ height 2 by decide).trans (height_mono hr)

private theorem trim_arith {r H : ℕ} (hH : 2 ≤ H) (hr : 4*H+2 ≤ r) :
    let e := (r-2)/(4*H)
    let n := r-e
    let q := (r+1)/2
    1 < n ∧ n ≤ r ∧ q ≤ n ∧ n ≤ 2*q ∧
      (H+1)*(2*q-n) ≤ 2*(n-q) ∧
      (4*H+1)*(n-1)+r ≤ (4*H+1)*r := by
  let e := (r-2)/(4*H)
  let n := r-e
  let q := (r+1)/2
  have he : 1 ≤ e := Nat.le_div_iff_mul_le (by omega : 0 < 4*H) |>.mpr (by omega)
  have hm : 4*H*e ≤ r-2 := Nat.mul_div_le _ _
  have hu : r-2 < 4*H*(e+1) := Nat.lt_mul_div_succ _ (by omega)
  have hd := Nat.mul_le_mul_right e hH
  have hp : 8*e ≤ r-2 := by
    rw [Nat.mul_assoc] at hm
    omega
  have ht : (H+1)*(2*q-n) ≤ 2*(n-q) := by
    have hw : 2*q - n ≤ 2*e := by unfold q n; omega
    have := Nat.mul_le_mul_left (H+1) hw
    rw [show (H+1)*(2*e) = 2*(H*e)+2*e by ring] at this
    rw [Nat.mul_assoc] at hm
    unfold q n at *
    omega
  have hx : (4*H+1)*(n-1)+r ≤ (4*H+1)*r := by
    have hn : (n-1)+(e+1) = r := by unfold n; omega
    have hk : r ≤ (4*H+1)*(e+1) := by rw [add_mul,one_mul]; omega
    exact (Nat.add_le_add_left hk _).trans (by rw [← Nat.mul_add,hn])
  exact ⟨by omega,by omega,by omega,by omega,ht,hx⟩

theorem trimmed_spec {r : ℕ} (hr : 4 * height r + 2 ≤ r) :
    let n := trimmedRank r + 1
    let q := (r+1)/2
    1 < n ∧ n ≤ r ∧ q ≤ n ∧ n ≤ 2*q ∧
      (height r + 1)*(2*q-n) ≤ 2*(n-q) ∧
      (4*height r+1)*trimmedRank r + r ≤ (4*height r+1)*r := by
  have h := trim_arith (height_two (r := r) (by omega)) hr
  dsimp only at h ⊢
  unfold trimmedRank
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r-(r-2)/(4*height r))]
  exact h

theorem trim_budget {r : ℕ} (hr : 4 * height r + 2 ≤ r) :
    let n := trimmedRank r + 1
    let q := (r+1)/2
    (2*(n:ℝ))^n * linearRadius r ^ (2*(n-q)) < 1 := by
  let n := trimmedRank r+1
  let q := (r+1)/2
  obtain ⟨hn, hnr, hq, hu, hh, _⟩ := trimmed_spec hr
  change 1 < n at hn
  change n ≤ r at hnr
  change q ≤ n at hq
  change n ≤ 2*q at hu
  change (height r + 1)*(2*q-n) ≤ 2*(n-q) at hh
  have hstep : (2:ℝ) * n < 2 ^ (height r + 1) := by
    rw [pow_succ']
    have hx : n < 2 ^ height r := hnr.trans_lt (lt_two_height r)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hx) (by norm_num)
  have hpow : (2*(n:ℝ))^(2*q-n) ≤ 2 ^ (2*(n-q)) := by
    apply (pow_le_pow_left₀ (by positivity) hstep.le _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hh
  have he : (2*(n:ℝ))^(2*(n-q)) < (2*((r:ℝ)+1))^(2*(n-q)) := by
    have h1 : n < r+1 := by omega
    have hnq : q < n := by
      by_contra! hbad
      have ha : 1 ≤ height r + 1 := Nat.succ_pos _
      have := Nat.le_mul_of_pos_left (2*q-n) ha
      omega
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (by exact_mod_cast h1) (by norm_num))
      (by positivity) (by omega)
  change (2*(n:ℝ))^n * linearRadius r ^ (2*(n-q)) < 1
  unfold linearRadius
  rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
  calc
    _ = (2*(n:ℝ))^(2*q-n) * (2*(n:ℝ))^(2*(n-q)) := by
      rw [← pow_add,show 2*q-n+2*(n-q) = n by omega]
    _ < 2^(2*(n-q)) * (2*((r:ℝ)+1))^(2*(n-q)) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpow he (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; ring

end LogRank
