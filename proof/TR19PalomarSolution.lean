module
public import TR19PalomarOriginalBridge
@[expose] public section
set_option autoImplicit false
namespace Palomar.TR19
open Effective
section
variable {d : ℕ} (n : Fin d → ℕ)
theorem palomar_answer (_hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) :
    (solve n).Identifies (tau n ^ 2) ∧ (∃! s : ℝ, (solve n).Contains s) ∧
    ∀ s : ℝ, (solve n).Contains s →
      IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
        (Real.sqrt s) ∧
      IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
        (Real.sqrt s) ∧
      ∃ T : Tensor n, frobSq n T = 1 ∧ spectral n T = Real.sqrt s := by
  simpa only [Bridge.identifies_eq, Bridge.contains_eq, Bridge.solve_eq, Bridge.tau_eq,
    Bridge.spectral_eq, Bridge.frobSq_eq] using TensorFrontiers.TR19.answer n _hd hn hm

theorem palomar_entrywise (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) :
    let out := solve n
    let root := fun s : ℝ =>
      (out.lower : ℝ) ≤ s ∧ s ≤ (out.upper : ℝ) ∧
      out.coefficients.foldr (fun (z : ℤ) (acc : ℝ) => (z : ℝ) + s * acc) (0 : ℝ) = 0
    0 < out.lower ∧ (∃! s, root s) ∧
    ∀ s, root s →
      (∀ T : (∀ i, Fin (n i)) → ℝ, ∃ x : ∀ i, Fin (n i) → ℝ,
        (∀ i, ∑ j, x i j ^ 2 = 1) ∧
        Real.sqrt s * Real.sqrt (∑ a, T a ^ 2) ≤ |∑ a, T a * ∏ i, x i (a i)|) ∧
      ∃ U : (∀ i, Fin (n i)) → ℝ, (∑ a, U a ^ 2) = 1 ∧
        (∀ x : ∀ i, Fin (n i) → ℝ, (∀ i, ∑ j, x i j ^ 2 = 1) →
          |∑ a, U a * ∏ i, x i (a i)| ≤ Real.sqrt s) ∧
        ∃ y : ∀ i, Fin (n i) → ℝ, (∀ i, ∑ j, y i j ^ 2 = 1) ∧
          |∑ a, U a * ∏ i, y i (a i)| = Real.sqrt s := by
  simpa only [Bridge.solve_lower, Bridge.solve_upper, Bridge.solve_coeffs] using
    TensorFrontiers.TR19.entrywise n hd hn hm
end
namespace Small
variable {a b c : ℕ}
theorem palomar_exact_three (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 8) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by
  simpa only [Bridge.tau_eq, Bridge.Small_score_eq] using
    TensorFrontiers.TR19.Small.exact_three ha hab hbc hc

theorem palomar_periodic (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h8 : a ≤ 8)
    (h : regular a (b % 8) (min 8 (b % 8 + (c-b)))) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by
  have h' : TensorFrontiers.TR19.Small.regular a (b % 8) (min 8 (b % 8 + (c-b))) := by
    simpa only [Bridge.Small_regular_eq] using h
  simpa only [Bridge.tau_eq, Bridge.Small_score_eq] using
    TensorFrontiers.TR19.Small.periodic ha hab hbc h8 h' 
end Small
namespace Xor
theorem palomar_table {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 8) (h : (a,b,c,d) ∉ omitted) :
    tau ![a,b,c,d] = 1 / Real.sqrt (counts 4 ![a,b,c,d] 0 : ℝ) := by
  have h' : (a,b,c,d) ∉ TensorFrontiers.TR19.Xor.omitted := by
    simpa only [Bridge.Xor_omitted_eq] using h
  simpa only [Bridge.tau_eq, Bridge.Xor_counts_eq] using
    TensorFrontiers.TR19.Xor.table ha hab hbc hcd hd h' 
end Xor
end Palomar.TR19

#print axioms Palomar.TR19.palomar_answer
#print axioms Palomar.TR19.palomar_entrywise
#print axioms Palomar.TR19.Small.palomar_exact_three
#print axioms Palomar.TR19.Small.palomar_periodic
#print axioms Palomar.TR19.Xor.palomar_table
