import MoPrice

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {M : I → I → ℤ} {t h r : ℤ} {x y : I → ℤ}

def Table (M : I → I → ℤ) (h t : ℤ) :=
   (∀ i j, |M i j| ≤ h ∧ M i j % 2 = h % 2) ∧
   (∀ i, 2 - h ≤ M i i) ∧ (∀ i, ∑ j, M i j = 1 - t)

def Fixed (M : I → I → ℤ) (x : I → ℤ) :=
   ∀ i, x i = ∑ j, M i j * x j

theorem raise_two (T : Table M h t) (f : Fixed M x) (i k : I) (s : ℕ) :
    (2 : ℤ)^s ∣ x i - x k := by
  induction s generalizing i k with
  | zero => simp
  | succ s ih =>
    have w : x i - x k = ∑ j, (M i j - M k j) * (x j - x k) := by
      calc
        x i - x k = (∑ j, M i j * x j) - ∑ j, M k j * x j := by rw [← f i,← f k]
        _ = _ := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, T.2.2, sub_self, zero_mul, sub_zero]
          simp only [sub_mul, sum_sub_distrib]
    rw [w, pow_succ']
    apply dvd_sum
    intro j _
    apply mul_dvd_mul _ (ih j k)
    have a := (T.1 i j).2
    have b := (T.1 k j).2
    omega

theorem rigid (T : Table M h t) (f : Fixed M x) (pt : 1 ≤ t) (i : I) :
    x i = 0 := by
  have he : ∀ k, x k = x i := by
    intro k
    let s := (x k - x i).natAbs
    have d : (2 : ℤ)^s ∣ (s : ℤ) := by
      have a := raise_two T f k i s
      dsimp only [s]
      rcases le_total 0 (x k - x i) with h | h
      · rwa [Int.natCast_natAbs, abs_of_nonneg h]
      · rwa [Int.natCast_natAbs, abs_of_nonpos h, dvd_neg]
    have l : (s : ℤ) < (2 : ℤ)^s := by exact_mod_cast Nat.lt_two_pow_self
    have q := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) l d
    omega
  have g : x i = (1 - t)*x i := by
    conv => lhs; rw [f i]
    simp_rw [he]
    rw [← sum_mul, T.2.2 i]
  have u : t*x i = 0 := by linarith
  exact (mul_eq_zero.mp u).resolve_left (by omega)

end SignalPair
