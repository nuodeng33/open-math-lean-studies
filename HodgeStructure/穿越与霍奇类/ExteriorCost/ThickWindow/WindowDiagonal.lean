import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.Basic

/-! The diagonal divisibility step in a Smith basis. -/

namespace ThickWindow

variable {R : Type*} [CommRing R] [IsDomain R] {s : R}

theorem cancel_order (hs : s ≠ 0) (x : R) {a b m : ℕ} (hab : a+b ≤ m)
    (h : s^m ∣ s^a * x) : s^b ∣ x := by
  have h' : s^(a+b) ∣ s^a * x := dvd_trans (pow_dvd_pow s hab) h
  rw [pow_add] at h'
  obtain ⟨z,hz⟩ := h'
  refine ⟨z, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero a hs)
  simpa only [mul_assoc] using hz

variable {ι : Type*} (h : ι → ℕ)

def cut (u : ℕ) (x : ι → R) (i : ι) := if h i ≤ u then 0 else x i

def closed (s : R) (v : ℕ) (x : ι → R) := ∀ i, s^v ∣ s^(h i) * x i

def agree (s : R) (b : ℕ) (x y : ι → R) := ∀ i, s^b ∣ x i - y i

def long (u : ℕ) (y : ι → R) := ∀ i, h i ≤ u → y i = 0

theorem keep_long (hs : s ≠ 0) {u n b : ℕ} (hb : b ≤ n)
    {x : ι → R} (hc : closed h s (u+n) x) : agree s b x (cut h u x) := by
  intro i
  unfold cut
  by_cases hi : h i ≤ u
  · rw [ite_eq_left hi, sub_zero]
    exact cancel_order hs _ (a := h i) (m := u+n) (by omega) (hc i)
  · rw [ite_eq_right hi, sub_self]
    exact ⟨0, (mul_zero _).symm⟩

omit [IsDomain R] in
theorem lift_long {u n : ℕ} (gap : ∀ i, h i ≤ u ∨ u+n ≤ h i)
    {x : ι → R} (hx : long h u x) : closed h s (u+n) x := by
  intro i
  rcases gap i with hi|hi
  · rw [hx _ hi, mul_zero]
    exact ⟨0, (mul_zero _).symm⟩
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _

theorem diagonal_image (hs : s ≠ 0) {u n b : ℕ} (hb : b ≤ n)
    (gap : ∀ i, h i ≤ u ∨ u+n ≤ h i) (x : ι → R) :
    (∃ y, closed h s (u+n) y ∧ agree s b x y) ↔
      (∃ z, long h u z ∧ agree s b x z) := by
  constructor
  · rintro ⟨y,hy,e⟩
    refine ⟨cut h u y, fun i hi => ite_eq_left hi, ?_⟩
    intro i
    rw [← sub_add_sub_cancel (x i) (y i) (cut h u y i)]
    exact dvd_add (e i) (keep_long h hs hb hy i)
  · rintro ⟨z,hz,e⟩
    exact ⟨z,lift_long h gap hz,e⟩

theorem boundary_long (hs : s ≠ 0) {u n m : ℕ}
    (hm : u+n ≤ m) (gap : ∀ i, h i ≤ u ∨ u+n ≤ h i)
    (y : ι → R) (hc : closed h s m (fun i => s * y i)) :
    ∃ x, closed h s (u+n) x ∧ agree s (n-1) y x := by
  apply (diagonal_image h hs (Nat.sub_le n 1) gap y).mpr
  refine ⟨cut h u y, fun i hi => ite_eq_left hi, ?_⟩
  intro i
  unfold cut
  by_cases hi : h i ≤ u
  · rw [ite_eq_left hi, sub_zero]
    by_cases hn : n = 0
    · rw [hn, Nat.zero_sub, pow_zero]
      exact ⟨_,(one_mul _).symm⟩
    have hw := hc i
    rw [← mul_assoc, ← pow_succ] at hw
    exact cancel_order hs _ (a := h i + 1) (m := m) (by omega) hw
  · rw [ite_eq_right hi, sub_self]
    exact ⟨0, (mul_zero _).symm⟩

end ThickWindow
