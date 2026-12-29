import DriftPoint

noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing Matrix
open scoped Polynomial
attribute [local instance] jetLocal jetComplete
variable {K : Type*} [Field K] {n k h : ℕ}

theorem firstTerm {A : Type*} [CommRing A] (u t : A) (ht : t^2 = 0) (h : ℕ) :
    t * term u t h = t*u^h := by
  induction h using Nat.twoStepInduction with
  | zero => simp [term]
  | one => simp [term]
  | more n _ hb =>
    rw [term,mul_sub,←mul_assoc t t,←pow_two,ht,zero_mul,sub_zero,pow_succ' u (n+1)]
    rw [mul_left_comm t u,hb,mul_left_comm t u]

theorem basePower (K : Type*) [Field K] (n : ℕ) (hk : 0 < k) (h : ℕ) :
    (term X (C (parameter K n k)) h).map (residue (J K n)) ≠ 0 := by
  rw [atTerm K n hk]
  exact pow_ne_zero _ X_ne_zero

theorem fails (K : Type*) [Field K] (hk : 0 < k) (h : ℕ) :
    ¬term X (C (parameter K k k)) (h+1) ∣ term X (C (parameter K k k)) (h+2) := by
  let t := parameter K k k
  let a := term X (C t) (h+1)
  have ht : (C t)^2 = 0 := by
    rw [←map_pow,(parameterPower K k k 2).mpr (by omega),map_zero]
  intro hf
  have hh : a ∣ C t * X^h := by
    rw [←firstTerm X _ ht]
    rw [term] at hf
    change a ∣ X * a - C t * term X (C t) h at hf
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_left a X) hf
  let r : (J K k)[X] := Polynomial.C t * Polynomial.X^h
  have he : (r : (J K k)⟦X⟧) = C t * X^h := by simp [r]
  have hc : r.degree < ↑(central a) := by
    rw [atHeight K k hk]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr ?_)
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le t _)
      (by rw [Polynomial.natDegree_X_pow];exact Nat.lt_succ_self h)
  have hz := smallMultiple (basePower K k hk (h+1)) hc (by rw [he];exact hh)
  have hn := congrArg (fun p : (J K k)[X] => p.coeff h) hz
  simp [r] at hn
  exact parameterNonzero K k hn

end MovingPole
