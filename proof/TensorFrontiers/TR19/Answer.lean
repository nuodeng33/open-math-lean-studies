module

public import TensorFrontiers.TR19.Effective.Arithmetic
public import TensorFrontiers.TR19.Effective.Dispatch

/-! A total map from mode sizes to an integer polynomial and a rational
isolating interval. The real-analytic definitions occur only in its proof. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19

open Effective

variable {d : ℕ} (n : Fin d → ℕ)

/-- All branches are executable definitions. The fallback has extraordinarily
large size bounds and is intended as a finite specification. -/
def solve : Output :=
  match dispatch d n with
  | some m => linear m
  | none => arithmetic n

theorem solve_correct (hm : Monotone n) (hn : ∀ i, 2 ≤ n i) :
    (solve n).Identifies (tau n ^ 2) := by
  rw [solve]
  cases he : dispatch d n with
  | none =>
    exact arithmetic_correct n (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hn i))
  | some m =>
    obtain ⟨hp,heq⟩ := dispatch_sound n hn hm he
    rw [heq]
    exact linear_correct hp

/-- The single positive isolated root gives the exact sharp constant,
including both optimization formulations of TR-19. -/
theorem answer (_hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) :
    (solve n).Identifies (tau n ^ 2) ∧ (∃! s : ℝ, (solve n).Contains s) ∧
    ∀ s : ℝ, (solve n).Contains s →
      IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
        (Real.sqrt s) ∧
      IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
        (Real.sqrt s) ∧
      ∃ T : Tensor n, frobSq n T = 1 ∧ spectral n T = Real.sqrt s := by
  have hc := solve_correct n hm hn
  exact ⟨hc,Output.unique hc,fun _ hs => Output.sharp hc (fun i => lt_of_lt_of_le
    (by decide : 0 < 2) (hn i)) hs⟩

/-- The problem in coordinates. The output is specified only by integer
coefficients, rational endpoints and Horner evaluation. At the positive
square root every tensor satisfies the inequality and a unit tensor attains it. -/
theorem entrywise (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) :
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
  have hp (i : Fin d) : 0 < n i := lt_of_lt_of_le (by decide : 0 < 2) (hn i)
  obtain ⟨hc,hu,hs⟩ := answer n hd hn hm
  have equiv (s : ℝ) :
      (((solve n).lower : ℝ) ≤ s ∧ s ≤ ((solve n).upper : ℝ) ∧
        (solve n).coefficients.foldr (fun (z : ℤ) (acc : ℝ) => (z : ℝ) + s * acc)
          (0 : ℝ) = 0) ↔ (solve n).Contains s := by
    rw [horner,Output.Contains,Set.mem_Icc,and_assoc]
  refine ⟨hc.2.1,?_,?_⟩
  · obtain ⟨s,hs',huniq⟩ := hu
    exact ⟨s,(equiv _).mpr hs',fun r hr => huniq r ((equiv _).mp hr)⟩
  intro s hroot
  obtain ⟨_,hbound,U,hunit,hopt⟩ := hs s ((equiv _).mp hroot)
  constructor
  · intro T
    obtain ⟨x,hx,he⟩ := spectral_attained n hp T
    exact ⟨x,hx,(hbound.1 T).trans_eq he.symm⟩
  obtain ⟨y,hy,he⟩ := spectral_attained n hp U
  exact ⟨U,hunit,fun x hx => (abs_contract_le_spectral n hp U x hx).trans_eq hopt,
    y,hy,he.trans hopt⟩

end TensorFrontiers.TR19
