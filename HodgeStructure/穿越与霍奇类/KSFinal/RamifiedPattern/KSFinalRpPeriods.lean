import KSFinalRpSeparate
import Mathlib.Data.Nat.Factorial.Basic

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}

/-- A block contributes one simple branch period and a complementary
period outside the window. An inactive block has only the long period. -/
def span (m : ℕ) := 4*m+1

def period (j : Fin m) := m + j.val + 1

def GoodOrder (m N : ℕ) : Prop :=
  0 < N ∧ ∀ a, 0 < a → a ≤ span m → a.Coprime N

theorem good_order (m t : ℕ) : ∃ N ≥ t, GoodOrder m N := by
  let M := (span m).factorial
  refine ⟨M*t+1,?_,Nat.succ_pos _,?_⟩
  · have hl : t ≤ M*t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    omega
  intro a ha hl
  have hc : M.Coprime (M*t+1) := (Nat.coprime_mul_left_add_right _ _ _).2
    (Nat.coprime_one_right _)
  exact hc.of_dvd_left (Nat.dvd_factorial ha hl)

theorem long_period (hn : GoodOrder m N) (he : 0 < e) (hm : e ≤ 2*m)
    {p : ℕ} (hp : 2*m < p) (hu : p ≤ span m) : ¬ p ∣ e*N := by
  rw [(hn.2 p (by omega) hu).dvd_mul_right]
  exact fun h => (not_lt_of_ge (Nat.le_of_dvd he h)) (hm.trans_lt hp)

theorem period_exact (hn : GoodOrder m N) (he : 0 < e) (hm : e ≤ 2*m)
    (j : Fin m) : period j ∣ e*N ↔ e = period j := by
  have hj := j.isLt
  have ht : 0 < period j := by unfold period; omega
  have hu : period j ≤ span m := by unfold period span; omega
  rw [(hn.2 _ ht hu).dvd_mul_right]
  constructor
  · rintro ⟨u,hu⟩
    have hm' : m < period j := by unfold period; omega
    by_cases h : 2 ≤ u
    · have hl := Nat.mul_le_mul_left (period j) h
      rw [Nat.mul_two,← hu] at hl
      omega
    have h1 : u = 1 := by
      by_contra hne
      have h0 : u = 0 := by omega
      rw [h0,mul_zero] at hu
      omega
    rwa [h1,mul_one] at hu
  · rintro rfl
    exact dvd_refl _

theorem period_injective (m : ℕ) : Function.Injective (@period m) := by
  intro i j h
  unfold period at h
  omega

end RamifiedPattern
end
end KSFinal
