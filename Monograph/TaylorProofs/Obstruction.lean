module

public import TaylorProofs.SquareRoot
public import MatrixCertificates.Taylor32Five
import all MatrixCertificates.Taylor32Root

/-! The inverse-variable obstruction, including the exact seventeenth coefficient. -/
@[expose] public section
namespace MultiplicationBudget.Taylor32.Paper
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

noncomputable section

def reversedQ : Series := (reflect 32 normalized : ℝ[X])

theorem reversedQ_at (k : ℕ) (hk : k ≤ 32) :
    PowerSeries.coeff k reversedQ = (coeffQ (32-k) : ℝ) := by
  rw [reversedQ,Polynomial.coeff_coe,coeff_reflect,revAt_le hk,normalized_coeff]

theorem monicQ : PowerSeries.coeff 0 reversedQ = 1 := by
  rw [reversedQ_at 0 (by decide)]
  exact_mod_cast (by decide +kernel : coeffQ (32-0) = 1)

theorem unique_taylor_root :
    ∃! L : Series, PowerSeries.coeff 0 L = 1 ∧ L^2 = reversedQ :=
  unique_root _ monicQ

private def table (n : ℕ) : ℚ :=
  (Taylor32.rootRat.reverse ++ [-4514400312954241 / 277326388342554624])[n]?.getD 0

private def initial : Series := PowerSeries.mk fun i => (table i : ℝ)

private theorem table_zero : PowerSeries.coeff 0 initial = 1 := by
  rw [initial,PowerSeries.coeff_mk]
  exact_mod_cast (by decide +kernel : table 0 = 1)

private theorem table_square (i : Fin 18) :
    PowerSeries.coeff i.val (initial^2) = PowerSeries.coeff i.val reversedQ := by
  have h : ∀ k : Fin 18, (∑ j ∈ Finset.range (k.val+1), table j * table (k.val-j)) =
      coeffQ (32-k.val) := by decide +kernel
  rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    reversedQ_at _ (by omega),← h i]
  simp only [initial,PowerSeries.coeff_mk,Rat.cast_sum,Rat.cast_mul]

/-- After multiplying the formal series by x^16, this is the coefficient of x^(-1). -/
theorem inverse_coefficient (L : Series) (hL : PowerSeries.coeff 0 L = 1) (hs : L^2 = reversedQ) :
    PowerSeries.coeff 17 L = -4514400312954241 / 277326388342554624 := by
  have ha : PowerSeries.coeff 17 L = PowerSeries.coeff 17 initial :=
    agree _ _ hL table_zero 17 (fun k hk => by rw [hs]; exact (table_square ⟨k,by omega⟩).symm)
  rw [ha,initial,PowerSeries.coeff_mk]
  exact_mod_cast (by decide +kernel : table 17 = -4514400312954241 / 277326388342554624)

def reversedS (s : ℝ[X]) : Series := (reflect 16 s : ℝ[X])

theorem square_error (L : Series) (hL : PowerSeries.coeff 0 L = 1) (hs : L^2 = reversedQ)
    (s : ℝ[X]) (hm : s.Monic) (hd : s.natDegree = 16)
    (he : (normalized-s^2).natDegree ≤ 14) :
    PowerSeries.X ^ 18 ∣ (L - reversedS s) := by
  have h0 : PowerSeries.coeff 0 (reversedS s) = 1 := by
    rw [reversedS,Polynomial.coeff_coe,coeff_reflect,revAt_zero,← hd]
    exact hm.coeff_natDegree
  have hs' : reversedS s ^ 2 = ↑(reflect 32 (s^2)) := by
    rw [reversedS,pow_two,pow_two,show 32 = 16+16 from rfl,reflect_mul s s hd.le hd.le,
      Polynomial.coe_mul]
  refine PowerSeries.X_pow_dvd_iff.mpr fun n hn => ?_
  rw [map_sub,sub_eq_zero]
  apply agree _ _ hL h0 n
  intro k hk
  have hc := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt he (show 14 < 32-k by omega))
  rw [coeff_sub,sub_eq_zero] at hc
  rw [hs,hs',reversedQ,Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_reflect,
    coeff_reflect,revAt_le (show k ≤ 32 by omega),hc]

theorem forced_zero (L : Series) (hL : PowerSeries.coeff 0 L = 1) (hs : L^2 = reversedQ)
    (s : ℝ[X]) (hm : s.Monic) (hd : s.natDegree = 16)
    (he : (normalized-s^2).natDegree ≤ 14) : PowerSeries.coeff 17 L = 0 := by
  have h := PowerSeries.X_pow_dvd_iff.mp (square_error L hL hs s hm hd he) 17 (by decide)
  rw [map_sub,sub_eq_zero,reversedS,Polynomial.coeff_coe,coeff_reflect,
    revAt_eq_self_of_lt (by decide : 16 < 17),coeff_eq_zero_of_natDegree_lt (by omega)] at h
  exact h

theorem no_five : ¬ Computes (inputs ℝ) 5 normalized := by
  intro h
  have h32 : normalized.coeff 32 = 1 := by
    rw [normalized_coeff]
    exact_mod_cast (by decide +kernel : coeffQ 32 = 1)
  have h31 : normalized.coeff 31 = 0 := by
    rw [normalized_coeff]
    exact_mod_cast (by decide +kernel : coeffQ 31 = 0)
  have hd := le_antisymm normalized_degree (le_natDegree_of_ne_zero (by rw [h32]; norm_num))
  have hm : normalized.Monic := by
    change normalized.coeff normalized.natDegree = 1
    rwa [hd]
  obtain ⟨s,sm,sd,_,he⟩ := TaylorLower.five_centered_square h hm hd h31
  obtain ⟨L,⟨hL,hs⟩,_⟩ := unique_taylor_root
  have hz := forced_zero L hL hs s sm sd he
  rw [inverse_coefficient L hL hs] at hz
  norm_num at hz

end

end MultiplicationBudget.Taylor32.Paper
