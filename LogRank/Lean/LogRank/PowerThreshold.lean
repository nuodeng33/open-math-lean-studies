module

public import LogRank.Growth

/-! Passing from a family of thresholds to every positive real exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


theorem cap_exists (B m r : ℕ) (hm : 0 < m) :
    ∃ b : ℕ, B ≤ b ∧ 1 ≤ b ∧ r ≤ b^m ∧ b^m ≤ (B+2)^m * (r+1) := by
  let P (b : ℕ) := B+1 ≤ b ∧ r ≤ b^m
  have h : ∃ b, P b := by
    refine ⟨B+r+1,by omega,?_⟩
    have hx := Nat.pow_le_pow_right (by omega : 0 < B+r+1) hm
    rw [pow_one] at hx
    omega
  classical
  let b := Nat.find h
  have hb : P b := Nat.find_spec h
  obtain ⟨hb₁,hb₂⟩ := hb
  refine ⟨b,by omega,by omega,hb₂,?_⟩
  by_cases hc : b ≤ B+2
  · exact (Nat.pow_le_pow_left hc _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd : (b-1)^m < r := lt_of_not_ge fun h' =>
    Nat.find_min h (by change b-1 < b; omega) ⟨by omega,h'⟩
  calc
    _ ≤ (2*(b-1))^m := Nat.pow_le_pow_left (by omega) _
    _ = 2^m * (b-1)^m := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

def BelowPowers (N : ℕ) :=
  ∀ m : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ b^m → Computes f (b^N)

def Subpolynomial :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (LogRankConjecture.detCommComplexity f : ℝ) ≤
        C * ((LogRankConjecture.commMatrix f).rank + (1:ℝ)) ^ ε

theorem below_powers {N : ℕ} (h : BelowPowers N) : Subpolynomial := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt ((N:ℝ)/ε)
  have hm' : 0 < m := by exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (N:ℝ)/ε) hm
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h m)
  refine ⟨(((B:ℝ)+2)^m)^ε,by positivity,?_⟩
  intro X Y _ _ f
  let r := (bitMatrix f).rank
  obtain ⟨b,hb,hb',hr,hcap⟩ := cap_exists B m r hm'
  have hd := (hB b hb X Y f hr).cost_le
  rw [matrix_eq]
  calc
    _ ≤ (b:ℝ)^N := by exact_mod_cast hd
    _ ≤ ((b:ℝ)^m)^ε := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast_mul (Nat.cast_nonneg b)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb')
        ((div_lt_iff₀ hε).mp hm).le
    _ ≤ _ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcap) hε.le

end LogRank.Rounds
