module

public import MatrixCertificates.Taylor32Target
public import Mathlib.RingTheory.PowerSeries.Basic

/-! Represent a square root at infinity by its power series in the inverse variable after removing the leading power. -/
@[expose] public section
namespace MultiplicationBudget.Taylor32.Paper
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000
noncomputable section
open PowerSeries

abbrev Series := PowerSeries ℝ

def b (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (a (n+1) - ∑ i : Fin n, b a (i.val+1) * b a (n-i.val)) / 2
termination_by n => n
decreasing_by all_goals omega

def root (P : Series) : Series := PowerSeries.mk (b (fun n => PowerSeries.coeff n P))

lemma start (P : Series) : PowerSeries.coeff 0 (root P) = 1 := by
  rw [root,PowerSeries.coeff_mk,b]

theorem square_coeff (L : Series) (hL : PowerSeries.coeff 0 L = 1) (n : ℕ) :
    PowerSeries.coeff (n+1) (L^2) = 2 * PowerSeries.coeff (n+1) L +
      ∑ i : Fin n, PowerSeries.coeff (i.val+1) L * PowerSeries.coeff (n-i.val) L := by
  rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,hL,one_mul,Nat.sub_self,mul_one]
  ring

theorem square (P : Series) (hp : PowerSeries.coeff 0 P = 1) :
    root P ^ 2 = P := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [pow_two,PowerSeries.coeff_mul]; simp [hp,start]
  | succ n =>
    rw [square_coeff _ (start P)]
    simp only [root,PowerSeries.coeff_mk]
    rw [b]
    ring

theorem agree (L M : Series) (hL : PowerSeries.coeff 0 L = 1)
    (hM : PowerSeries.coeff 0 M = 1) (n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k (L^2) = PowerSeries.coeff k (M^2)) :
    PowerSeries.coeff n L = PowerSeries.coeff n M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hL,hM]
    | succ n =>
      have he (j : ℕ) (hj : j ≤ n) : PowerSeries.coeff j L = PowerSeries.coeff j M :=
        ih j (by omega) (fun k hk => h k (by omega))
      have hs : (∑ i : Fin n, PowerSeries.coeff (i.val+1) L * PowerSeries.coeff (n-i.val) L) =
          ∑ i : Fin n, PowerSeries.coeff (i.val+1) M * PowerSeries.coeff (n-i.val) M := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he (i.val+1) (by omega),he (n-i.val) (by omega)]
      have hx := h (n+1) le_rfl
      rw [square_coeff _ hL,square_coeff _ hM,hs] at hx
      exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_right_cancel hx)

theorem unique_root (P : Series) (hp : PowerSeries.coeff 0 P = 1) :
    ∃! L : Series, PowerSeries.coeff 0 L = 1 ∧ L^2 = P := by
  refine ⟨root P,⟨start P,square P hp⟩,fun L h => ?_⟩
  exact PowerSeries.ext fun n => agree _ _ h.1 (start P) n (by rw [h.2,square P hp]; simp)

end

end MultiplicationBudget.Taylor32.Paper
