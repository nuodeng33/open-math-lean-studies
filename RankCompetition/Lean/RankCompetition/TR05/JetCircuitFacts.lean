module

public import RankCompetition.TR05.JetCircuitLaunch
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Counts for distributing the integer rank bound across equal rows. -/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Jet.Circuit.EqualRows

theorem zeroBounds {q : ℕ} (hq : 4 ≤ q) :
    ∃ s : ℕ, (3*q)^3 / (3*(3*q)-2) = 3*q*q+s ∧ 0 < s ∧ s+2 ≤ q := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 3*(3*(4+x))-2 = 9*x+34 by omega]
  set r := (3*(4+x))^3 / (9*x+34)
  have h : 0 < 9*x+34 := by omega
  have hl : 3*(4+x)*(4+x) < r := by
    apply Nat.lt_of_mul_lt_mul_right (c := r) (a := 9*x+34)
    have ht : (3*(4+x))^3 < r*(9*x+34)+(9*x+34) := Nat.lt_div_mul_add h
    nlinarith
  have hu : r < 3*(4+x)*(4+x)+(4+x)-1 := by
    apply Nat.lt_of_mul_lt_mul_right (c := _) (a := 9*x+34)
    have ht : r*(9*x+34) ≤ (3*(4+x))^3 := Nat.div_mul_le_self _ _
    rw [show 3*(4+x)*(4+x)+(4+x)-1 = 3*(4+x)*(4+x)+(3+x) by omega]
    nlinarith
  exact ⟨r-3*(4+x)*(4+x), by omega, by omega, by omega⟩

theorem oneBounds {q : ℕ} (hq : 2 ≤ q) :
    ∃ s : ℕ, (3*q+1)^3 / (3*(3*q+1)-2) = (3*q+1)*q+s ∧
       3*q+1 ≤ 2*s ∧ s ≤ 2*q := by
  rw [show 3*(3*q+1)-2 = 9*q+1 by omega]
  set r := (3*q+1)^3 / (9*q+1)
  have h : 0 < 9*q+1 := by omega
  have hl : 2*((3*q+1)*q)+(3*q+1) < 2*r+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 9*q+1)
    have ht : (3*q+1)^3 < r*(9*q+1)+(9*q+1) := Nat.lt_div_mul_add h
    nlinarith
  have hu : r < (3*q+1)*q+2*q+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 9*q+1)
    have ht : r*(9*q+1) ≤ (3*q+1)^3 := Nat.div_mul_le_self _ _
    nlinarith
  exact ⟨r-(3*q+1)*q, by omega, by omega, by omega⟩

theorem twoBounds {q : ℕ} (hq : 1 ≤ q) :
    ∃ s : ℕ, (3*q+2)^3 / (3*(3*q+2)-2) = (3*q+2)*q+s ∧
      0 < s ∧ s < 3*q+2 := by
  rw [show 3*(3*q+2)-2 = 9*q+4 by omega]
  set r := (3*q+2)^3 / (9*q+4)
  have h : 0 < 9*q+4 := by omega
  have hl : (3*q+2)*q < r := by
    apply Nat.lt_of_mul_lt_mul_right (a := 9*q+4)
    have ht : (3*q+2)^3 < r*(9*q+4)+(9*q+4) := Nat.lt_div_mul_add h
    nlinarith
  have hu : r < (3*q+2)*q+(3*q+2) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 9*q+4)
    have ht : r*(9*q+4) ≤ (3*q+2)^3 := Nat.div_mul_le_self _ _
    nlinarith
  exact ⟨r-(3*q+2)*q, by omega, by omega, by omega⟩

theorem count {n q s : ℕ} (hs : s ≤ n) (f : Fin n → ℕ)
    (hf : ∀ i, f i = if i.val < s then q+1 else q) :
    (∑ i, f i) = n*q+s := by
  let e : Fin s ↪ Fin n := ⟨fun i => ⟨i.val,by omega⟩,
    fun i j hij => Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)⟩
  have he : (univ.filter fun i : Fin n => i.val < s) = univ.map e := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  have hsum : (∑ i, f i) = ∑ i : Fin n, (q + if i.val < s then 1 else 0) := by
    apply sum_congr rfl
    intro i _
    rw [hf]
    split <;> simp
  rw [hsum, sum_add_distrib, ← card_filter, he, card_map, card_fin, sum_const, card_fin]
  simp

theorem fewer {n r : ℕ} (hr : 2*n < r) (extra : Fin n → Bool) :
    (∑ i, (if extra i then 2 else 1 : ℕ)) < r := by
  have h : (∑ i, (if extra i then 2 else 1 : ℕ)) =
      ∑ i, (1 + if extra i then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro i _
    split <;> rfl
  rw [h, sum_add_distrib, ← card_filter, sum_const, card_fin]
  simp
  have hb := card_filter_le (univ : Finset (Fin n)) (fun i => extra i = true)
  rw [card_fin] at hb
  omega

end RankCompetition.TR05.Jet.Circuit.EqualRows
