import FermatWordCross
import FermatWordLift
import Mathlib.Tactic.FieldSimp

namespace FermatWord
noncomputable section

variable {d : ℕ} [NeZero d]

def place (a : ZMod d) : ℝ := a.val / (d : ℝ)
def orient (a : ZMod d) (v : ℤ) : ZMod d := if v > 0 then -a else a

theorem zero_divisor (n : ℤ) (q : ℕ) (hq : 0 < q) :
    Int.fract ((n : ℝ) / q) = 0 ↔ (q : ℤ) ∣ n := by
  have hn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Int.fract_eq_zero_iff, Set.mem_range, dvd_def]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u, ?_⟩
    rw [mul_comm]
    have ht := (eq_div_iff hn).mp hu
    exact_mod_cast ht.symm
  · rintro ⟨z,rfl⟩
    refine ⟨z, (eq_div_iff hn).mpr ?_⟩
    simp [mul_comm]

theorem hit (a : ZMod d) (ha : a ≠ 0) (v : ℤ) (hv : v ≠ 0)
    (u s : ℕ) (hs : 0 < s) :
    Int.fract (place a + v * ((u : ℝ) / (d*s))) = 0 ↔
        v.natAbs * u ≡ (orient a v).val * s [MOD d * s] := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hh : place a + v * ((u : ℝ) / (d*s)) =
      (((a.val : ℤ) * s + v * u : ℤ) : ℝ) / ((d*s : ℕ) : ℝ) := by
    unfold place
    push_cast
    field_simp
  rw [hh, zero_divisor _ _ (Nat.mul_pos hd hs), Nat.modEq_iff_dvd]
  unfold orient
  rcases lt_or_gt_of_ne hv with hn | hp
  · simp only [ite_eq_right (not_lt.mpr hn.le), Nat.cast_mul,
       Int.natCast_natAbs, abs_of_neg hn, neg_mul, sub_neg_eq_add]
  · simp only [ite_eq_left hp, ZMod.neg_val, ite_eq_right ha, Nat.cast_mul,
       Int.natCast_natAbs, abs_of_pos hp, Int.ofNat_sub (ZMod.val_lt a).le]
    rw [sub_mul, sub_sub, dvd_sub_right (dvd_refl ((d : ℤ) * s))]


theorem sum_line {A : Type} [AddCommGroup A] {I : Type} [Fintype I]
    (a : I → ZMod d) (ha : ∀ i, a i ≠ 0)
    (v : I → ℤ) (hv : ∀ i, v i ≠ 0) (c : ℝ)
    (hc : ∀ t : ℝ, (∀ i, Int.fract (place (a i) + v i * t) ≠ 0) →
      (∑ i, Int.fract (place (a i) + v i * t)) = c)
    (f : ZMod d → A) (hf : Distributed f) (ho : ∀ x, f (-x) = -f x) :
    (∑ i, f (a i)) = 0 := by
  have hn (i : I) : orient (a i) (v i) ≠ 0 := by
    unfold orient
    split <;> simp [ha]
  have h := jumps_in_level f hf (fun i => (v i).natAbs)
    (fun i => Int.natAbs_pos.mpr (hv i)) (fun i => orient (a i) (v i)) hn
    (fun i => -turn (v i))
  have piece (i : I) : -turn (v i) • f (orient (a i) (v i)) = f (a i) := by
    unfold turn orient
    by_cases h : 0 < v i <;> simp [h,ho]
  simp_rw [piece] at h
  apply h
  intro s u hs _
  let r : ℝ := u / ((d : ℝ) * s)
  have hc' (t : ℝ)
      (h0 : ∀ i, Int.fract (place (a i) + v i * r + v i * t) ≠ 0) :
      (∑ i, Int.fract (place (a i) + v i * r + v i * t)) = c := by
    simp_rw [add_assoc, ← mul_add] at h0 ⊢
    exact hc (r+t) h0
  have hz := all_cross (fun i => place (a i) + v i * r) (fun i => (v i : ℝ))
    (fun i => Int.cast_ne_zero.mpr (hv i)) c hc'
  conv_rhs => rw [← neg_zero, ← hz, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold r
  simp only [hit _ (ha i) _ (hv i) u s hs]
  split <;> simp


end
end FermatWord
