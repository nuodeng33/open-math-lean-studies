import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

namespace FermatWord
noncomputable section

open ArithmeticFunction

variable {n : ℕ} [NeZero n] {R : Type} [CommRing R] [IsDomain R]

theorem mask (a : ZMod n) :
    (∑ e ∈ n.divisors, if e ∣ a.val then moebius e else 0) =
    if a.val.Coprime n then (1 : ℤ) else 0 := by
  have eqn : (n.divisors.filter (fun e => e ∣ a.val)) = (a.val.gcd n).divisors := by
    ext e
    rw [Finset.mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have hp : a.val.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_right a.val (NeZero.pos n)).ne'
    simp only [hp, NeZero.ne n, ne_eq, not_false_eq_true, true_and, and_comm]
  rw [← Finset.sum_filter,eqn,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

theorem sum_at (χ : ZMod n → R) (ha : ∀ a b, χ (a+b) = χ a * χ b)
    (hp : ∀ a, χ a = 1 ↔ a = 0)
    (e : ℕ) (he : e ∈ n.properDivisors) :
    (∑ a : ZMod n, if e ∣ a.val then χ a else 0) = 0 := by
  let g (a : ZMod n) : R := if e ∣ a.val then χ a else 0
  obtain ⟨hen,hl⟩ := Nat.mem_properDivisors.mp he
  have hz : (e : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mem_properDivisors he) hl
  have aux (a : ZMod n) : g (a+↑e) = g a * χ e := by
    have key : (a+↑e).val ≡ a.val + e [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    simp only [g, key.dvd_iff hen, Nat.dvd_add_left (dvd_refl e), ha]
    split <;> simp
  have eqn : (∑ a, g a) * χ e = (∑ a, g a) := by
    rw [Finset.sum_mul]
    have heq := Equiv.sum_comp (Equiv.addRight (e : ZMod n)) g
    change (∑ a, g (a+↑e)) = (∑ a, g a) at heq
    simpa only [aux] using heq
  change (∑ a, g a) = 0
  by_contra h
  exact hz ((hp _).mp (mul_left_cancel₀ h (eqn.trans (mul_one _).symm)))

theorem ramanujan (χ : ZMod n → R) (ha : ∀ a b, χ (a+b) = χ a * χ b)
    (hp : ∀ a, χ a = 1 ↔ a = 0) :
    (∑ u : (ZMod n)ˣ, χ u) = (moebius n : R) := by
  let S := Finset.univ.filter (fun a : ZMod n => a.val.Coprime n)
  have eqn : (∑ u : (ZMod n)ˣ, χ u) = ∑ a ∈ S, χ a := by
    have h (a : ZMod n) : a ∈ S ↔ a.val.Coprime n := by simp [S]
    rw [Finset.sum_subtype S h]
    exact Fintype.sum_equiv ZMod.unitsEquivCoprime _ _ (fun _ => rfl)
  have factor (a : ZMod n) : (if a.val.Coprime n then χ a else 0) =
      ∑ e ∈ n.divisors, (moebius e : R) * (if e ∣ a.val then χ a else 0) := by
    have h := congrArg (fun z : ℤ => (z : R) * χ a) (mask a)
    simp only [Int.cast_sum, Finset.sum_mul, apply_ite Int.cast, Int.cast_zero,
      Int.cast_one, ite_mul, zero_mul, one_mul] at h
    simpa only [mul_ite, mul_zero] using h.symm
  rw [eqn]
  unfold S
  rw [Finset.sum_filter]
  simp_rw [factor]
  rw [Finset.sum_comm, ← Nat.insert_self_properDivisors (NeZero.ne n),
      Finset.sum_insert Nat.self_notMem_properDivisors]
  simp_rw [← Finset.mul_sum]
  have alone : (∑ a : ZMod n, if n ∣ a.val then χ a else 0) = 1 := by
    rw [Finset.sum_eq_single (0:ZMod n)]
    · simp [hp]
    · intro a _ hne
      have h := ((ZMod.natCast_eq_zero_iff a.val n).not.mp (by
        rwa [ZMod.natCast_zmod_val]))
      simp [h]
    · simp
  rw [alone, mul_one, Finset.sum_eq_zero (fun e he => by rw [sum_at χ ha hp e he,mul_zero]),add_zero]


theorem totient_bound (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  suffices h : n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) from h.1
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    by_cases h2 : p = 2
    · subst p
      refine ⟨?_, fun h => (h (dvd_mul_right 2 n)).elim⟩
      by_cases hn : 2 ∣ n
      · rw [Nat.totient_mul_of_dvd hn, mul_pow]
        nlinarith [ih.1]
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hn]
        simpa using Nat.mul_le_mul_left 2 (ih.2 hn)
    · have hx : 3 ≤ p := by have := hp.two_le; omega
      have h : p ≤ (p.totient)^2 := by
        rw [Nat.totient_prime hp]
        have he : p = p-1+1 := by omega
        nlinarith [show 2 ≤ p-1 by omega]
      have base := Nat.pow_le_pow_left (Nat.totient_super_multiplicative p n) 2
      rw [mul_pow] at base
      constructor
      · have wider := Nat.mul_le_mul h ih.1
        nlinarith
      · intro hn
        have hn' : ¬2 ∣ n := fun hdn => hn (dvd_mul_of_dvd_right hdn p)
        exact le_trans (Nat.mul_le_mul h (ih.2 hn')) base

omit [IsDomain R] in
theorem character_push {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (a : H → R) :
    (Fintype.card H : R) * ∑ g : G, a (f g) = (Fintype.card G : R) * ∑ h : H, a h := by
  have push (h : H) : ∑ g : G, a (h * f g) = ∑ g : G, a (f g) := by
    obtain ⟨b,rfl⟩ := hf h
    have eqn := Equiv.sum_comp (Equiv.mulLeft b) (fun g => a (f g))
    change (∑ g, a (f (b * g))) = _ at eqn
    simpa only [map_mul] using eqn
  have pull (g : G) : ∑ h : H, a (h * f g) = ∑ h : H, a h :=
    Equiv.sum_comp (Equiv.mulRight (f g)) a
  have eqn := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun h g => a (h * f g))
  simpa only [push, pull, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using eqn

end
end FermatWord
