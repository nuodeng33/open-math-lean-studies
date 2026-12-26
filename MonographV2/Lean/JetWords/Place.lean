import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Exact coordinate operations on integers packed in base 2^w. -/
namespace JetWords

theorem add_or_and (a b : ℕ) : a + b = (a ||| b) + (a &&& b) := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain rfl | h := Nat.eq_zero_or_pos b
    · simp
    have hr := ih h (a := a / 2)
    have h₁ := Nat.mod_add_div a 2
    have h₂ := Nat.mod_add_div b 2
    have h₃ := Nat.mod_add_div (a ||| b) 2
    have h₄ := Nat.mod_add_div (a &&& b) 2
    rw [Nat.or_mod_two, Nat.or_div_two] at h₃
    have hm : (a &&& b) % 2 = a % 2 &&& b % 2 := Nat.and_mod_two_pow (n:=1)
    have hd : (a &&& b) / 2 = a / 2 &&& b / 2 := Nat.and_div_two_pow (n:=1)
    rw [hm,hd] at h₄
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;>
      simp [ha,hb] at h₃ h₄ <;> omega

variable {ι : Type*} {w : ℕ} {e : ι → ℕ}

def unsigned (w : ℕ) (e : ι → ℕ) (x : ι → ℕ) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, x i * 2^(w * e i)

private theorem unique_bit (he : Function.Injective e)
    {k l : ι} {j : ℕ} (lk : w * e k ≤ j) (uk : j - w * e k < w)
    (ll : w * e l ≤ j) (ul : j - w * e l < w) : k = l := by
  apply he
  rcases lt_trichotomy (e k) (e l) with a|a|a
  · have h := Nat.mul_le_mul_left w a
    rw [Nat.mul_succ] at h
    omega
  · exact a
  · have h := Nat.mul_le_mul_left w a
    rw [Nat.mul_succ] at h
    omega

private theorem small_of_bit {y k : ℕ} (hy : y < 2^w) (h : y.testBit k = true) :
    k < w := by
  by_contra! hkw
  have he : y.testBit k = false :=
    Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hkw))
  simp [he] at h

theorem bit_iff (he : Function.Injective e) {x : ι → ℕ} (hx : ∀ i, x i < 2^w)
    (s : Finset ι) (j : ℕ) :
    (unsigned w e x s).testBit j = true ↔
    ∃ i ∈ s, w * e i ≤ j ∧ (x i).testBit (j - w * e i) = true := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [unsigned]
  | @insert i s hi ih =>
    have hd : (x i * 2^(w*e i) &&& unsigned w e x s) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.zero_testBit]
      by_cases hk : (unsigned w e x s).testBit k = true
      · obtain ⟨l,hl,hle,hlx⟩ := (ih k).mp hk
        by_cases hle' : w * e i ≤ k
        · have hneq : (x i).testBit (k - w * e i) ≠ true := by
            intro hit
            exact hi ((unique_bit he hle' (small_of_bit (hx i) hit) hle
              (small_of_bit (hx l) hlx)).symm ▸ hl)
          simp [hneq]
        · simp [hle']
      · simp [hk]
    rw [show unsigned w e x (insert i s) = x i * 2^(w * e i) + unsigned w e x s by
           simp [unsigned,hi], add_or_and, hd, Nat.add_zero, Nat.testBit_or,
        Nat.testBit_mul_two_pow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    simp

/-- Extract selected bits in every digit after a common right shift.
The bound on the mask excludes bits from neighboring coordinates. -/
theorem parallel_and (he : Function.Injective e)
    {x y : ι → ℕ} {t : ℕ} (ht : t ≤ w)
    (hx : ∀ i, x i < 2^w) (hy : ∀ i, y i < 2^(w-t)) (s : Finset ι) :
    ((unsigned w e x s >>> t) &&& unsigned w e y s) =
      unsigned w e (fun i => (x i >>> t) &&& y i) s := by
  have hy' : ∀ i, y i < 2^w := fun i =>
    (hy i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hr : ∀ i, ((x i >>> t) &&& y i) < 2^w :=
    fun i => Nat.and_lt_two_pow _ (hy' i)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    bit_iff he hx, bit_iff he hy', bit_iff he hr]
  constructor
  · rintro ⟨⟨i,hi,li,hxi⟩,⟨k,hk,lk,hyk⟩⟩
    have up := small_of_bit (hy k) hyk
    have eq : i = k := unique_bit he li (small_of_bit (hx i) hxi)
      (by omega) (by omega)
    subst i
    refine ⟨k,hk,lk,?_⟩
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, ← Nat.add_sub_assoc lk]
    exact ⟨hxi,hyk⟩
  · rintro ⟨i,hi,li,h⟩
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, ← Nat.add_sub_assoc li] at h
    exact ⟨⟨i,hi,by omega,h.1⟩,i,hi,li,h.2⟩

end JetWords
