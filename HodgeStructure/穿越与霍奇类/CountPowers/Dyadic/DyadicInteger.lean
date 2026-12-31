import DyadicBit

namespace DyadicBit

def sign (w : ℕ → ℤ) (n : ℕ) : ℤ := 1-2*w n

def modTwo (w : ℕ → ℤ) (n : ℕ) : F := w n

theorem reduce {d : ℕ} {w : ℕ → ℤ} (h : Opposite d w) : Opposite d (modTwo w) := by
  intro n
  simp only [modTwo,h n,Int.cast_sub,Int.cast_one]

theorem expandSign (d : ℕ) (w a : ℕ → ℤ) (n : ℕ) :
    conv d (sign w) a n = (∑ i ∈ Finset.range d, a i) - 2 * conv d w a n := by
  simp only [conv,sign,Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem evenAll {w a : ℕ → ℤ} {k : ℕ}
    (h : Opposite (2^k) w) (hz : ∀ n, conv (2^k) (sign w) a n = 0) :
    ∀ i < 2^k, 2 ∣ a i := by
  have same : ∀ n, conv (2^k) (modTwo w) (modTwo a) n =
      (conv (2^k) w a 0 : ℤ) := by
    intro n
    have e := (hz n).trans (hz 0).symm
    rw [expandSign,expandSign] at e
    have t : conv (2^k) w a n = conv (2^k) w a 0 := by omega
    rw [← t]
    simp only [conv,modTwo,Int.cast_sum,Int.cast_mul]
  intro i hi
  have hh := independent k (reduce h) same i hi
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) 2).mp hh

theorem divide {w a : ℕ → ℤ} {k : ℕ}
    (h : Opposite (2^k) w) (hz : ∀ n, conv (2^k) (sign w) a n = 0) :
    ∀ n, conv (2^k) (sign w) (fun i => a i / 2) n = 0 := by
  intro n
  have e : conv (2^k) (sign w) (fun i => a i / 2) n * 2 = conv (2^k) (sign w) a n := by
    unfold conv
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_right_comm,Int.ediv_mul_cancel (evenAll h hz i (Finset.mem_range.mp hi))]
  rw [hz] at e
  omega

theorem arbitrary {w a : ℕ → ℤ} {k : ℕ}
    (h : Opposite (2^k) w) (hz : ∀ n, conv (2^k) (sign w) a n = 0) (p : ℕ) :
    ∀ i < 2^k, 2^p ∣ a i := by
  induction p generalizing a with
  | zero => intro i _; rw [pow_zero]; exact one_dvd _
  | succ p ih =>
    intro i hi
    obtain ⟨q,hq⟩ := ih (divide h hz) i hi
    refine ⟨q,?_⟩
    calc
      _ = a i / 2 * 2 := (Int.ediv_mul_cancel (evenAll h hz i hi)).symm
      _ = _ := by rw [hq,pow_succ]; ring

theorem intIndependent {w a : ℕ → ℤ} {k : ℕ}
    (h : Opposite (2^k) w) (hz : ∀ n, conv (2^k) (sign w) a n = 0) :
    ∀ i < 2^k, a i = 0 := by
  intro i hi
  by_contra bad
  have hd := Int.natAbs_dvd_natAbs.mpr (arbitrary h hz (a i).natAbs i hi)
  rw [Int.natAbs_pow] at hd
  exact Nat.not_le.mpr Nat.lt_two_pow_self (Nat.le_of_dvd (Int.natAbs_pos.mpr bad) hd)

def layer (w a : ℕ → ℕ → ℤ) (k n : ℕ) : ℤ :=
  conv (2^(k+1)) (sign (w k)) (a k) n

def Total (w a : ℕ → ℕ → ℤ) (top n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range top, layer w a i n

variable {w a : ℕ → ℕ → ℤ}

theorem halfShift (hw : ∀ k, Opposite (2^(k+1)) (w k)) (a : ℕ → ℕ → ℤ) (k n : ℕ) :
    layer w a k (n + 2^(k+1)) = -layer w a k n := by
  unfold layer conv
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_right_comm n _ i,sign,sign,hw k _]
  ring

theorem belowShift (hw : ∀ k, Opposite (2^(k+1)) (w k)) (a : ℕ → ℕ → ℤ)
    (k l : ℕ) (h : k < l) (n : ℕ) :
    layer w a k (n + 2^(l+1)) = layer w a k n := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    rw [pow_succ (2:ℕ) (l+1),Nat.mul_two,← add_assoc]
    by_cases hl : k=l
    · subst l
      rw [halfShift hw,halfShift hw,neg_neg]
    · rw [ih (by omega),ih (by omega)]

theorem simultaneous (hw : ∀ k, Opposite (2^(k+1)) (w k)) {top : ℕ}
    (h : ∀ n, Total w a top n = 0) :
    ∀ k < top, ∀ i < 2^(k+1), a k i = 0 := by
  induction top with
  | zero => intro k hk; omega
  | succ t ih =>
    have last : ∀ n, layer w a t n = 0 := by
      intro n
      have p := h (n+2^(t+1))
      have q := h n
      unfold Total at p q
      rw [Finset.sum_range_succ,halfShift hw] at p
      rw [Finset.sum_range_succ] at q
      have zero : ∑ i ∈ Finset.range t, layer w a i (n+2^(t+1)) =
          ∑ i ∈ Finset.range t, layer w a i n := by
        apply Finset.sum_congr rfl
        intro i hi
        exact belowShift hw a i t (Finset.mem_range.mp hi) n
      rw [zero] at p
      omega
    intro k hk
    by_cases ht : k=t
    · subst k
      exact intIndependent (hw t) last
    · apply ih _ k (by omega)
      intro n
      have p := h n
      unfold Total at p ⊢
      rwa [Finset.sum_range_succ,last n,add_zero] at p

end DyadicBit
