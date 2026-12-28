module

public import LogRank.LongAsymptotic

/-! Round an integer root subject to a polynomial lower bound on the
auxiliary parameter. The two nested powers use the same integer. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Grade

variable {D r m : ℕ}
set_option exponentiation.threshold 70000

theorem coupled_base (hm : 1 ≤ m) : 2*(m+1)+2 ≤ (m+1)^3 := by
  have hb : 2 ≤ m+1 := by omega
  have hp : 4 ≤ (m+1)^2 := Nat.pow_le_pow_left hb 2
  rw [pow_succ]
  exact (by omega : 2*(m+1)+2 ≤ 4*(m+1)).trans (Nat.mul_le_mul_right _ hp)

theorem coupled_threshold (hm : 1 ≤ m) :
    ((2*(m+1)+2)^65536)^((m+1)*m) ≤ (m+1)^(393216*m^2) := by
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (coupled_base hm) 65536) _).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have hu := Nat.mul_le_mul_right m (show m+1 ≤ 2*m by omega)
  apply (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 65536 hu)).trans
  exact le_of_eq (by ring)

theorem coupled_root (hm : 1 ≤ m) (hr : (m+1)^(393216*m^2) ≤ r) :
    ∃ v : ℕ, (2*(m+1)+2)^65536 ≤ v ∧ r ≤ (v^(m+1))^m ∧ (v^(m+1))^m ≤ r^2 := by
  let q := (m+1)*m
  let a := (2*(m+1)+2)^65536
  have hq : 0 < q := by unfold q; positivity
  have ha : 2 ≤ a :=
    (show 2 ≤ 2*(m+1)+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have h₀ : a^q ≤ r := (coupled_threshold hm).trans hr
  have h₂ : 2^q ≤ r := (Nat.pow_le_pow_left ha q).trans h₀
  let P (v : ℕ) := r ≤ v^q
  have hex : ∃ v, P v := ⟨r,Nat.le_self_pow hq.ne' r⟩
  classical
  let v := Nat.find hex
  have hv : r ≤ v^q := Nat.find_spec hex
  have hl : a ≤ v := by
    by_contra! ht
    exact (Nat.pow_lt_pow_left ht hq.ne').not_ge (h₀.trans hv)
  have hu : (v-1)^q < r :=
    lt_of_not_ge fun ht => Nat.find_min hex (by change v-1 < v; omega) ht
  refine ⟨v,hl,?_,?_⟩
  · rw [← pow_mul]
    exact hv
  rw [← pow_mul]
  change v^q ≤ r^2
  calc
    _ ≤ (2*(v-1))^q := Nat.pow_le_pow_left (by omega) _
    _ = 2^q*(v-1)^q := Nat.mul_pow ..
    _ ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul h₂ hu.le

theorem coupled_power
    (h : ∀ m v : ℕ, 1 ≤ m → (2*(m+1)+2)^65536 ≤ v → r ≤ (v^(m+1))^m →
      D ≤ (v^(m+1))^8500)
    (hm : 1 ≤ m) (hr : (m+1)^(393216*m^2) ≤ r) : D^m ≤ r^17000 := by
  obtain ⟨v,hv,hlo,hhi⟩ := coupled_root hm hr
  apply le_trans (Nat.pow_le_pow_left (h m v hm hv hlo) m)
  rw [← pow_mul,Nat.mul_comm 8500 m,pow_mul]
  apply le_trans (Nat.pow_le_pow_left hhi 8500)
  rw [← pow_mul]

theorem coupled_index
    (h : ∀ m v : ℕ, 1 ≤ m → (2*(m+1)+2)^65536 ≤ v → r ≤ (v^(m+1))^m →
      D ≤ (v^(m+1))^8500)
    (h0 : D ≤ r+1) :
    ∃ m : ℕ, 1 ≤ m ∧ r+1 ≤ (m+2)^(393216*(m+1)^2) ∧ D^m ≤ (r+1)^17000 := by
  let P (m : ℕ) := 1 ≤ m ∧ r < (m+2)^(393216*(m+1)^2)
  have hex : ∃ m, P m := by
    refine ⟨r+1,by omega,?_⟩
    exact (show r < r+1+2 by omega).trans_le (Nat.le_self_pow (by positivity) _)
  classical
  let m := Nat.find hex
  have hs : P m := Nat.find_spec hex
  obtain ⟨hm,hu⟩ := hs
  refine ⟨m,hm,hu,?_⟩
  by_cases he : m = 1
  · rw [he,pow_one]
    exact h0.trans (Nat.le_self_pow (by decide) _)
  have hl : (m+1)^(393216*m^2) ≤ r := by
    by_contra! ht
    apply Nat.find_min hex (show m-1 < m by omega)
    exact ⟨by omega, by rwa [show m-1+2 = m+1 by omega,Nat.sub_add_cancel hm]⟩
  exact (coupled_power h hm hl).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

end LogRank.Grade
