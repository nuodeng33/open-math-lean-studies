import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace DyadicBit

abbrev F := ZMod 2

def Opposite {R : Type*} [AddGroupWithOne R] (d : ℕ) (w : ℕ → R) : Prop :=
  ∀ n, w (n+d) = 1 - w n

def conv {R : Type*} [CommRing R] (d : ℕ) (w a : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range d, a i * w (n+i)

theorem double : ∀ x : F, x+x = 0 := by decide
theorem neg : ∀ x : F, 1-x = 1+x := by decide
theorem vanish : ∀ x y : F, x+y = 0 ↔ x = y := by decide
theorem base : ∀ x y : F, x*y = x*(1-y) → x = 0 := by decide

def diff (d : ℕ) (w : ℕ → F) (n : ℕ) : F := w n + w (n+d)

theorem shorter {w : ℕ → F} {d : ℕ} (h : Opposite (d+d) w) :
    Opposite d (diff d w) := by
  intro n
  simp only [diff,add_assoc n d d,h n,neg]
  ac_rfl

theorem shift (d : ℕ) (w a : ℕ → F) (n : ℕ) :
    conv (d+d) w a n + conv (d+d) w a (n+d) =
      conv (d+d) (diff d w) a n := by
  unfold conv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [diff, mul_add, add_right_comm n d i]

theorem fold {w : ℕ → F} {d : ℕ} (h : Opposite d w) (a : ℕ → F) (n : ℕ) :
    conv (d+d) w a n = conv d w (fun i => a i + a (d+i)) n +
      ∑ i ∈ Finset.range d, a (d+i) := by
  unfold conv
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_assoc n d i, add_right_comm n d i, h, neg]
  ring

theorem merged {w a : ℕ → F} {d : ℕ}
    (ha : ∀ i < d, a i = a (d+i)) (n : ℕ) :
    conv (d+d) w a n = conv d (diff d w) a n := by
  unfold conv
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← ha i (Finset.mem_range.mp hi), ← add_assoc n d i, add_right_comm n d i, diff, mul_add]

theorem independent (k : ℕ) {w a : ℕ → F} {c : F}
    (h : Opposite (2^k) w) (eq : ∀ n, conv (2^k) w a n = c) :
    ∀ i < 2^k, a i = 0 := by
  induction k generalizing w a c with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst i
    have e := (eq 0).trans (eq 1).symm
    have hw := h 0
    simp only [pow_zero,zero_add] at hw
    simp only [pow_zero,conv,Finset.sum_range_one,add_zero,hw] at e
    exact base _ _ e
  | succ k ih =>
    let d := 2^k
    have hp : (2:ℕ)^(k+1) = d+d := by rw [pow_succ,Nat.mul_two]
    rw [hp] at h eq ⊢
    have hs := shorter h
    have q : ∀ n, conv d (diff d w) (fun i => a i + a (d+i)) n =
        -(∑ i ∈ Finset.range d, a (d+i)) := by
      intro n
      have ht := shift d w a n
      rw [eq,eq,double,fold hs] at ht
      exact eq_neg_of_add_eq_zero_left ht.symm
    have ha : ∀ i < d, a i = a (d+i) := fun i hi =>
      (vanish _ _).mp (ih hs q i hi)
    have e : ∀ n, conv d (diff d w) a n = c :=
      fun n => (merged ha n).symm.trans (eq n)
    intro i hi
    by_cases hi' : i < d
    · exact ih hs e i hi'
    · obtain ⟨j,rfl⟩ : ∃ j, i = d+j := ⟨i-d,by omega⟩
      have hj : j < d := by omega
      exact (ha j hj).symm.trans (ih hs e j hj)

end DyadicBit
