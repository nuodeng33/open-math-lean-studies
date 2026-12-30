import ChordShift

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ} {c : ℤ}

abbrev Mark (d : ℕ) := Option (Fin (d+1))
abbrev Row (d : ℕ) := Mark d → ℤ[X]

def score (m : ℕ) (c : ℤ) (T : Row d) :=
    joint m c fun i => T (some i)-T none

def balanced (m h : ℕ) (c : ℤ) (T : Row d) : Prop :=
    X^h+1 ∣ score m c T

def small (m h : ℕ) (c : ℤ) (T : Row d) : Prop :=
    balanced m h c T ∧ ∃ i, T i = 0

def zeroRead (m : ℕ) (T : Row d) : Prop := (m : ℤ) ∣ (T none).eval (-1)

def flat (d : ℕ) (u : ℤ[X]) : Row d := fun _ => u

theorem constant_ok (m h d : ℕ) (c : ℤ) (u : ℤ[X]) :
    balanced m h c (flat d u) := by
  simp [balanced,score,flat,joint]

theorem synchronized (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h)
    {T : Row d} (ht : balanced m h c T) (i : Mark d) :
    (m : ℤ) ∣ (T i).eval (-1) - (T none).eval (-1) := by
  cases i with
  | none => simp
  | some j =>
    have h0 := all_digits hm ho hd (T := fun i => T (some i) - T none) (c := c) ht j
    rwa [eval_sub] at h0

theorem small_read (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h)
    {T : Row d} (ht : small m h c T) : zeroRead m T := by
  obtain ⟨hh,j,hj⟩ := ht
  have he := synchronized hm ho hd hh j
  rwa [hj,eval_zero,zero_sub,dvd_neg] at he

theorem subtract {S T : Row d} (hs : balanced m h c S) (ht : balanced m h c T) :
    balanced m h c (S-T) := by
  have e : score m c (S-T) = score m c S - score m c T := by
    simp only [score,joint,Pi.sub_apply,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold balanced
  rw [e]
  exact dvd_sub hs ht

end
end CycleRead
