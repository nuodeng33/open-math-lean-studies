import MassNorm
import Mathlib.Data.Nat.Choose.Consecutive
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

/-! Exact threshold in the cyclic group ring. The relation is written in
    the polynomial presentation R[X]/((X+1)^N-1), with X = g - 1. -/
namespace MassBound
open Finset Polynomial

theorem binomial {N p : ℕ} (hp : Nat.Prime p) (hd : p ∣ N)
    (hn : 0 < N) : ¬ N ∣ N.choose p := by
  have le := Nat.le_of_dvd hn hd
  have h₁ : ¬ p ∣ (N-1).choose (p-1) := by
    rw [hp.dvd_choose_iff (by have := hp.pos; omega) (by omega)]
    rintro ⟨i,hi,hh⟩
    have hf := Nat.dvd_sub hd hh
    rw [show N - (N-1-i) = i+1 by omega] at hf
    have := Nat.le_of_dvd (Nat.succ_pos i) hf
    omega
  intro h
  have e := Nat.add_one_mul_choose_eq (N-1) (p-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hp.pos] at e
  apply h₁
  apply (Nat.mul_dvd_mul_iff_left hn).mp
  rw [e]
  exact mul_dvd_mul_right h p

noncomputable def norm (N : ℕ) : (ZMod N)[X] :=
  ∑ j ∈ range N, (X+1)^j

theorem coefficient {N k : ℕ} (hk : k < N) :
    (norm N).coeff k = (N.choose (k+1) : ZMod N) := by
  rw [norm,MassNorm.expansion,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,← C_eq_natCast,coeff_C_mul_X_pow]
  simp [hk]

theorem truncated {N q : ℕ} (h : N.Coprime q.factorial) :
    (X : (ZMod N)[X]) ^ q ∣ norm N := by
  have hz : (N : (ZMod N)[X]) = 0 := by
    rw [← C_eq_natCast, (ZMod.natCast_eq_zero_iff N N).mpr dvd_rfl, map_zero]
  have hh := MassNorm.factor h hz ((X : (ZMod N)[X])+1)
  rw [add_sub_cancel_right] at hh
  exact hh

theorem relation {N : ℕ} (hn : 2 ≤ N) :
    (X : (ZMod N)[X]) ^ N.minFac ∣ ((X+1)^N-1) := by
  have hpos := Nat.minFac_pos N
  have h : N.Coprime (N.minFac-1).factorial :=
    (Nat.coprime_factorial_iff (by omega)).mpr (by omega)
  have hh := mul_dvd_mul_right (truncated h) (X : (ZMod N)[X])
  rw [← pow_succ,Nat.sub_add_cancel hpos] at hh
  have eq := geom_sum_mul ((X : (ZMod N)[X])+1) N
  rw [add_sub_cancel_right] at eq
  rw [← eq]
  exact hh

theorem exactThreshold {N q : ℕ} (hn : 2 ≤ N) :
    (∃ P : (ZMod N)[X], X^q ∣ norm N + ((X+1)^N-1)*P) ↔ N.Coprime q.factorial := by
  constructor
  · rintro ⟨P,h⟩
    rw [Nat.coprime_factorial_iff (by omega)]
    by_contra! he
    have hx := dvd_trans (pow_dvd_pow _ he) h
    have hd := (dvd_add_left (dvd_mul_of_dvd_left (relation hn) P)).mp hx
    have hp := Nat.minFac_prime (n:=N) (by omega)
    have hl := Nat.minFac_le (n:=N) (by omega)
    have hu := hp.pos
    have hnz := X_pow_dvd_iff.mp hd (N.minFac-1) (by omega)
    rw [coefficient (by omega), Nat.sub_add_cancel hu, ZMod.natCast_eq_zero_iff] at hnz
    exact binomial hp (Nat.minFac_dvd N) (by omega) hnz
  · exact fun h => ⟨0,by simpa only [mul_zero,add_zero] using truncated h⟩

end MassBound
