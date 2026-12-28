module

public import WitnessCodes.Union

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open MeasureTheory

def saving (n : ℕ) (s : ℝ) := 1/((n:ℝ)^2*2^s)

def exponent (n h : ℕ) (s e : ℝ) :=
  2*(h:ℝ)^2+2*h*Real.logb 2 n-s*((h:ℝ)^2-h)+e

variable {s e : ℝ} {h n : ℕ}

lemma saving_log (pos : 0 < n) (s : ℝ) :
    saving n s = (2:ℝ)^(-(Real.logb 2 n*2+s)) := by
  have hp : (0:ℝ) < 2 := by norm_num
  rw [saving,one_div,Real.rpow_neg hp.le,Real.rpow_add hp,
    Real.rpow_mul hp.le,Real.rpow_logb hp (by norm_num) (by positivity),Real.rpow_two]

lemma saving_le (pos : 0 < n) (hs : 0 ≤ s) : saving n s ≤ 1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pos
  apply (div_le_one (by positivity : 0 < (n:ℝ)^2*2^s)).mpr
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (Real.one_le_rpow (by norm_num) hs)

lemma collapse (pos : 0 < n) (h : ℕ) (s e : ℝ) :
    (4:ℝ)^(h^2)*n^(2*h^2)*saving n s^(h^2-h)*2^e =
      (2:ℝ)^exponent n h s e := by
  have hp : (0:ℝ) < 2 := by norm_num
  have four : (4:ℝ)^(h^2) = 2^((2:ℝ)*(h^2:ℕ)) := by
    rw [Real.rpow_mul_natCast hp.le,Real.rpow_two]
    norm_num
  have term : (n:ℝ)^(2*h^2) = 2^(Real.logb 2 n*(2*h^2:ℕ)) := by
    rw [Real.rpow_mul_natCast hp.le,Real.rpow_logb hp (by norm_num) (by positivity)]
  rw [four,term,saving_log pos,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,
    ←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1
  unfold exponent
  rw [Nat.cast_sub (show h ≤ h^2 by nlinarith)]
  push_cast
  ring

theorem exponential_bound {ι : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : Set Ω} {Y : Ω → ι → ℤ} [Fintype ι]
    (bound : PatternBound μ G Y h (h^2) (saving n s) (2^e)) (pos : 0 < n) (hs : 0 ≤ s)
    (card : Fintype.card ι ≤ n) (large : 3 ≤ h) :
    μ.real {ω | ω ∈ G ∧ failure h (Y ω)} ≤ (2:ℝ)^exponent n h s e := by
  rw [←collapse pos]
  exact union_bound bound (by unfold saving;positivity) (saving_le pos hs) (by positivity)
    card large

end
end MultiplicationBudget.WitnessCodes
