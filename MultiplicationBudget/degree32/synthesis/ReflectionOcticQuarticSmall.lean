import Mathlib.Tactic

namespace MF25.ReflectionOcticQuarticSmall

variable {K : Type*} [Field K] [CharZero K]

theorem coefficients (P Q η : K) (he : η/2 + 28*P/27 + Q = 0)
    (hpq : P*Q = 0) (hη : η = 0 ∨ η = -6*(20*P + Q)) : P = 0 ∧ Q = 0 := by
  rcases mul_eq_zero.mp hpq with hp | hq
  · refine ⟨hp, ?_⟩
    rw [hp] at he hη
    rcases hη with h | h
    · rw [h] at he
      linear_combination he
    · rw [h] at he
      linear_combination -he / 2
  · refine ⟨?_, hq⟩
    rw [hq] at he hη
    rcases hη with h | h
    · rw [h] at he
      linear_combination 27 * he / 28
    · rw [h] at he
      linear_combination -27 * he / 1592

theorem vanishing (a f g s r n P Q η d : K)
    (h₁ : -8*a - 3*s = 0) (h₂ : -8 - 3*r = 0) (h₃ : 2*s*r = 0)
    (h₄ : -f + 2*d*s + r^2*P = 0)
    (h₅ : -8*a - 9*a*r - 9*s - 4*s*r + n/3 = 0)
    (h₆ : η/2 + 120*a - 6*a*g - 4*a*d*r + 20*P - 6*f - 4*d*s -
      2*r^2*P - 2*f*r - 2*g*s - 4*s*r + n + Q = 0)
    (hpq : P*Q = 0) (hη : η = 0 ∨ η = -6*(20*P + Q)) :
    a = 0 ∧ f = 0 ∧ s = 0 ∧ n = 0 ∧ P = 0 ∧ Q = 0 := by
  have hr : r = -8/3 := by linear_combination -h₂ / 3
  rw [hr] at h₃
  have hs : s = 0 := by linear_combination -3 * h₃ / 16
  rw [hs] at h₁
  have ha : a = 0 := by linear_combination -h₁ / 8
  rw [ha, hs] at h₅
  have hn : n = 0 := by linear_combination 3 * h₅
  rw [hr, hs] at h₄
  have hf : f = 64*P/9 := by linear_combination -h₄
  rw [ha, hs, hr, hn, hf] at h₆
  have he : η/2 + 28*P/27 + Q = 0 := by linear_combination h₆
  obtain ⟨hp, hq⟩ := coefficients P Q η he hpq hη
  exact ⟨ha, by simpa [hp] using hf, hs, hn, hp, hq⟩

#print axioms coefficients
#print axioms vanishing

end MF25.ReflectionOcticQuarticSmall
