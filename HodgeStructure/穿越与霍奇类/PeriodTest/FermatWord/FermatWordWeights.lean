import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors

namespace FermatWord

variable {d : ℕ} [NeZero d] {A : Type} [AddCommGroup A]

def push (n : ℕ) (f : ZMod d → A) (a : ZMod d) : A :=
  ∑ b : ZMod d, if (n : ZMod d) * b = a then f b else 0

def Distributed (f : ZMod d → A) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ∀ a : ZMod d, a ≠ 0 → p ∣ a.val →
    push p f a = f a

def Allowed (d s : ℕ) (a : ZMod d) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ s → p ∣ d → ¬ p ∣ a.val

theorem push_one (f : ZMod d → A) (a : ZMod d) :
    push 1 f a = f a := by
  simp [push]

theorem push_mul (n m : ℕ) (f : ZMod d → A) (a : ZMod d) :
    push n (push m f) a = push (n * m) f a := by
  unfold push
  have key (c : ZMod d) :
      (if (n : ZMod d) * c = a then
        ∑ b : ZMod d, if (m : ZMod d) * b = c then f b else 0
       else 0) =
      ∑ b : ZMod d, if (n : ZMod d) * c = a then
          if (m : ZMod d) * b = c then f b else 0
        else 0 := by
    by_cases h : (n : ZMod d) * c = a <;> simp [h]
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single ((m : ZMod d) * b)]
  · simp [mul_assoc]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem push_sum {I : Type} (s : Finset I) (n : ℕ)
    (f : I → ZMod d → A) (a : ZMod d) :
    push n (fun b => ∑ i ∈ s, f i b) a = ∑ i ∈ s, push n (f i) a := by
  unfold push
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (n : ZMod d) * b = a <;> simp [h]

def weight (f : ZMod d → A) (m : ℕ) : ZMod d → A :=
  fun a => f a - ∑ s ∈ m.properDivisors.attach,
     push (m / s.val) (weight f s.val) a
termination_by m
decreasing_by exact (Nat.mem_properDivisors.mp s.property).2

theorem recover (f : ZMod d → A) (m : ℕ) (hm : 0 < m) (a : ZMod d) :
    (∑ s ∈ m.divisors, push (m/s) (weight f s) a) = f a := by
  rw [← Nat.insert_self_properDivisors hm.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
      Nat.div_self hm, push_one, weight]
  rw [Finset.sum_attach m.properDivisors (fun i => push (m/i) (weight f i) a)]
  exact sub_add_cancel _ _

theorem weight_zero (f : ZMod d → A) (hf : Distributed f)
    (m : ℕ) (hm : 0 < m) (a : ZMod d) (ha : a ≠ 0)
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) (hpd : p ∣ d) (hpa : p ∣ a.val) :
    weight f m a = 0 := by
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    have hpos := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
    have hlt := Nat.div_lt_self hm hp.one_lt
    have hsub : (m / p).divisors ⊆ m.properDivisors := by
      intro s hs
      have hsm := Nat.dvd_of_mem_divisors hs
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans hsm (Nat.div_dvd_of_dvd hpm),
          lt_of_le_of_lt (Nat.le_of_dvd hpos hsm) hlt⟩
    have drop (s : ℕ) (hs : s ∈ m.properDivisors) (hex : s ∉ (m/p).divisors) :
        push (m/s) (weight f s) a = 0 := by
      obtain ⟨hsm, hlt'⟩ := Nat.mem_properDivisors.mp hs
      have hnd : ¬p ∣ m / s := by
        intro hd
        apply hex
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hpm).mpr (by
          rw [mul_comm]
          exact (Nat.dvd_div_iff_mul_dvd hsm).mp hd), hpos.ne'⟩
      have hps : p ∣ s :=
        (hp.dvd_mul.mp (show p ∣ s * (m/s) by rw [Nat.mul_div_cancel' hsm]; exact hpm)).resolve_right hnd
      unfold push
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : ((m/s : ℕ) : ZMod d) * b = a
      · rw [ite_eq_left hb]
        have hbn : b ≠ 0 := by
          intro hb0
          apply ha
          rw [← hb, hb0, mul_zero]

        have congr : m / s * b.val ≡ a.val [MOD d] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, hb]
        have hpv := (hp.dvd_mul.mp ((congr.dvd_iff hpd).mpr hpa)).resolve_left hnd
        exact ih s hlt' (Nat.pos_of_mem_properDivisors hs) b hbn hps hpv
      · rw [ite_eq_right hb]
    have split : (∑ s ∈ m.properDivisors, push (m/s) (weight f s) a) = f a := by
      rw [← Finset.sum_subset hsub drop, ← hf p hp hpd a ha hpa]
      calc
        _ = ∑ s ∈ (m/p).divisors, push p (push (m/p/s) (weight f s)) a := by
          apply Finset.sum_congr rfl
          intro s hs
          have hs' := Nat.dvd_of_mem_divisors hs
          have hsm := dvd_trans hs' (Nat.div_dvd_of_dvd hpm)
          have hpd' : p ∣ m / s := (Nat.dvd_div_iff_mul_dvd hsm).mpr (by
            rw [mul_comm]
            exact (Nat.dvd_div_iff_mul_dvd hpm).mp hs')
          rw [push_mul, Nat.div_div_eq_div_mul m p s, mul_comm p s,
            ← Nat.div_div_eq_div_mul m s p, Nat.mul_div_cancel' hpd']
        _ = push p f a := by
          rw [← push_sum]
          simp_rw [recover f (m/p) hpos]
    rw [weight]
    rw [Finset.sum_attach m.properDivisors (fun i => push (m/i) (weight f i) a)]
    rw [split, sub_self]

end FermatWord
