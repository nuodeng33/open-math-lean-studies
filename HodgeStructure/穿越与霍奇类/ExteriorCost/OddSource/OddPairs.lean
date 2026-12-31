import OddLift

namespace OddSource

variable {a b x y : ℤ}

theorem strictCenter (hb : 2 < b) (h : a*x+b*y=1) (hx : 2*|x| ≤ b) : 2*|x| < b := by
  by_contra! hn
  have hxx : 2*|x|=b := by omega
  have hd : b ∣ 2 := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0] at hxx
      refine ⟨a+2*y, ?_⟩
      nlinarith [congrArg (fun t : ℤ => a*t) hxx]
    · rw [abs_of_nonpos h0] at hxx
      refine ⟨-a+2*y, ?_⟩
      nlinarith [congrArg (fun t : ℤ => a*t) hxx]
  have := Int.le_of_dvd (by decide) hd
  omega

theorem otherCenter (ha : 2 ≤ a) (hb : 2 < b) (h : a*x+b*y=1) (hx : 2*|x| < b) :
    2*|y| ≤ a ∧ (2 < a → 2*|y| < a) := by
  have h0 := abs_sub 1 (a*x)
  rw [show 1-a*x=b*y by omega, abs_mul, abs_mul, abs_one, abs_of_nonneg (show 0 ≤ b by omega),
    abs_of_nonneg (show 0 ≤ a by omega)] at h0
  have hh : b*(2*|y|-a) ≤ 2-a := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2*|x| ≤ b-1 by omega) (show 0 ≤ a by omega)]
  constructor
  · by_contra! hbad
    nlinarith
  · intro he
    by_contra! hbad
    nlinarith

theorem pickPair (ha : 2 ≤ a) (hb : 2 < b) (hg : (a.gcd b : ℤ) = 1) :
    ∃ x y : ℤ, a*x+b*y=1 ∧ 2*|x| < b ∧ 2*|y| ≤ a ∧ (2 < a → 2*|y| < a) := by
  obtain ⟨x,y,h,hx⟩ := centerPair hg (by omega)
  have hx' := strictCenter hb h hx
  exact ⟨x,y,h,hx', otherCenter ha hb h hx'⟩

theorem thirdStep (hb : 4 ≤ b) (h : a = b-3) (hg : (a.gcd b : ℤ) = 1) :
    ∃ x y : ℤ, a*x+b*y=1 ∧ 3*(|x|+|y|) ≤ 2*b-1 := by
  have hn : ¬3 ∣ b := by
    intro hd
    have ha : 3 ∣ a := by rw [h]; exact Int.dvd_sub hd (dvd_refl _)
    have hx : (3 : ℕ) ∣ a.gcd b := Int.dvd_gcd ha hd
    omega
  have he : b = 3*(b/3)+1 ∨ b = 3*(b/3)+2 := by omega
  rcases he with h1|h2
  · refine ⟨b/3,1-b/3,?_,?_⟩
    · rw [h]
      nlinarith [congrArg (fun t : ℤ => t*(b/3)) h1]
    · rw [abs_of_nonneg (show 0 ≤ b/3 by omega), abs_of_nonpos (by omega)]
      omega
  · refine ⟨-(b/3)-1,b/3,?_,?_⟩
    · rw [h]
      nlinarith [congrArg (fun t : ℤ => t*(b/3)) h2]
    · rw [abs_of_nonpos (show -(b/3)-1 ≤ 0 by omega), abs_of_nonneg (by omega)]
      omega

end OddSource
