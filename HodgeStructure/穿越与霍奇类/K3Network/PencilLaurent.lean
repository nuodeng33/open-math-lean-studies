import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace KSPencil

def Away (a : ℚ) := ∀ i : ℤ, a + (i : ℚ) ≠ 0

def posRise (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => (a+(i:ℚ)) * posRise a i

def negRise (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => negRise a i / (a - ((i:ℚ)+1))

def rise (a : ℚ) : ℤ → ℚ
  | .ofNat i => posRise a i
  | .negSucc i => negRise a (i+1)

theorem negUnit {a : ℚ} (ha : Away a) (i : ℕ) : a - ((i:ℚ)+1) ≠ 0 := by
  simpa [sub_eq_add_neg] using ha (-((i:ℤ)+1))

theorem riseStep {a : ℚ} (ha : Away a) (i : ℤ) :
    rise a (i+1)=(a+(i:ℚ))*rise a i := by
  cases i with
  | ofNat n =>
    change posRise a (n+1) = (a+(Int.ofNat n:ℤ))*posRise a n
    simp [posRise]
  | negSucc n =>
    have hh : rise a (Int.negSucc n+1) = negRise a n := by
      cases n <;> rfl
    rw [hh]
    change negRise a n = (a+(Int.negSucc n:ℤ))*negRise a (n+1)
    rw [negRise]
    have he : a+((Int.negSucc n:ℤ):ℚ) = a - ((n:ℚ)+1) := by simp [sub_eq_add_neg]
    rw [he,mul_div_cancel₀ _ (negUnit ha n)]

theorem riseUnit {a : ℚ} (ha : Away a) (i : ℤ) : rise a i ≠ 0 := by
  have hu (n : ℕ) : posRise a n ≠ 0 := by
    induction n with
    | zero => simp [posRise]
    | succ n ih =>
      rw [posRise]
      exact mul_ne_zero (by simpa using ha (n:ℤ)) ih
  have hv (n : ℕ) : negRise a n ≠ 0 := by
    induction n with
    | zero => simp [negRise]
    | succ n ih => rw [negRise]; exact div_ne_zero ih (negUnit ha n)
  cases i with
  | ofNat n => exact hu _
  | negSucc n => exact hv _

def test (b c a : ℚ) (i l m : ℤ) :=
  (rise b i * rise c l * rise a m) / rise (b+c+a) (i+l+m)

structure Keys (b c a : ℚ) : Prop where
  first : Away b
  second : Away c
  third : Away a
  total : Away (b+c+a)

variable {b c a : ℚ}

theorem relation (h : Keys b c a) (i l m : ℤ) :
    test b c a (i+1) l m + test b c a i (l+1) m + test b c a i l (m+1) =
       test b c a i l m := by
  unfold test
  rw [show i+1+l+m=i+l+m+1 by omega,
    show i+(l+1)+m=i+l+m+1 by omega, show i+l+(m+1)=i+l+m+1 by omega]
  rw [riseStep h.first, riseStep h.second, riseStep h.third, riseStep h.total]
  have hn := h.total (i+l+m)
  have ht := riseUnit h.total (i+l+m)
  field_simp
  push_cast
  ring

theorem left (h : Keys b c a) (i l m : ℤ) :
    (b+(i:ℚ))*test b c a i l (m+1)=(a+(m:ℚ))*test b c a (i+1) l m := by
  unfold test
  rw [show i+1+l+m=i+l+(m+1) by omega,riseStep h.third,riseStep h.first]
  ring

theorem right (h : Keys b c a) (i l m : ℤ) :
    (c+(l:ℚ))*test b c a i l (m+1)=(a+(m:ℚ))*test b c a i (l+1) m := by
  unfold test
  rw [show i+(l+1)+m=i+l+(m+1) by omega,riseStep h.third,riseStep h.second]
  ring

theorem normalized (b c a : ℚ) : test b c a 0 0 0=1 := by
  change (1*1*1:ℚ)/1=1
  norm_num

end KSPencil