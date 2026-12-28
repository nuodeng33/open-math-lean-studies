module

public import LogRank.LogLogRate

/-! An upper integer root for the two nested powers in a long round. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Rounds

variable {r m D : ℕ}
set_option exponentiation.threshold 20000

theorem long_exponent (hm : 1 ≤ m) :
    32768*(m+1)^2*((m+1)*m) ≤ 262144*m^4 := by
  have h : m+1 ≤ 2*m := by omega
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 32768 (Nat.pow_le_pow_left h 2))
    (Nat.mul_le_mul_right m h))
  exact le_of_eq (by ring)

theorem long_root (hm : 1 ≤ m) (hr : 2^(262144*m^4) ≤ r) :
    ∃ v : ℕ, 2^(32768*(m+1)^2) ≤ v ∧ r ≤ (v^(m+1))^m ∧ (v^(m+1))^m ≤ r^2 := by
  let e := (m+1)*m
  let a := 32768*(m+1)^2
  have he : 0 < e := by unfold e; positivity
  have ha : 1 ≤ a := by change 0 < a; unfold a; positivity
  have h₀ : (2^a)^e ≤ r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (long_exponent hm)).trans hr
  have hp : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h₂ : 2^e ≤ r := (Nat.pow_le_pow_left hp e).trans h₀
  have hr' : 0 < r := (Nat.two_pow_pos e).trans_le h₂
  let P (v : ℕ) := r ≤ v^e
  have hex : ∃ v, P v := by
    refine ⟨r,?_⟩
    simpa [P] using Nat.pow_le_pow_right hr' (show 1 ≤ e from he)
  classical
  let v := Nat.find hex
  have hv : r ≤ v^e := Nat.find_spec hex
  have hl : 2^a ≤ v := by
    by_contra! ht
    exact (Nat.pow_lt_pow_left ht he.ne').not_ge (h₀.trans hv)
  have hu : (v-1)^e < r :=
    lt_of_not_ge fun ht => Nat.find_min hex (by change v-1 < v; omega) ht
  refine ⟨v,hl,?_,?_⟩
  · rw [← pow_mul]
    exact hv
  rw [← pow_mul]
  change v^e ≤ r^2
  calc
    _ ≤ (2*(v-1))^e := Nat.pow_le_pow_left (by omega) _
    _ = 2^e*(v-1)^e := Nat.mul_pow ..
    _ ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul h₂ hu.le

theorem long_power
    (h : ∀ m v : ℕ, 1 ≤ m → 2^(32768*(m+1)^2) ≤ v → r ≤ (v^(m+1))^m →
      D ≤ (v^(m+1))^8500)
    (hm : 1 ≤ m) (hr : 2^(262144*m^4) ≤ r) : D^m ≤ r^17000 := by
  obtain ⟨v,hv,hlo,hhi⟩ := long_root hm hr
  apply le_trans (Nat.pow_le_pow_left (h m v hm hv hlo) m)
  rw [← pow_mul,Nat.mul_comm 8500 m,pow_mul]
  apply le_trans (Nat.pow_le_pow_left hhi 8500)
  rw [← pow_mul]

end LogRank.Rounds
