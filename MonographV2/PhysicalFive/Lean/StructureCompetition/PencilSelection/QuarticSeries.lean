module

public import StructureCompetition.PencilSelection.MixedSeries

/-!
# The four terms of the reversed centered quartic

PAIR-OBSTRUCTION.md §3. The quadratic, linear and constant
coefficients all remain independent during extraction of the
quotient rows. The cubic coefficient is zero by centering.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Q L F G H S : ℝ[X]} {γ b : ℝ}

theorem quartic_series (h : MonicBlock 1 Q) :
    headSeries 4 Q = 1 + PowerSeries.C (Q.coeff 2)*PowerSeries.X^2 +
      PowerSeries.C (Q.coeff 1)*PowerSeries.X^3 +
      PowerSeries.C (Q.coeff 0)*PowerSeries.X^4 := by
  apply PowerSeries.ext
  intro n
  have ht : Q.coeff 4 = 1 := h.2
  have hc : Q.coeff 3 = 0 := h.next
  rw [head_coeff,map_add,map_add,map_add,PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul_X_pow,PowerSeries.coeff_C_mul_X_pow,PowerSeries.coeff_one]
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [reversed_index,ht,hc]
  have hd : 4 < n := by omega
  rw [revAt_eq_self_of_lt hd,coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hd)]
  simp [show n ≠ 0 by omega,show n ≠ 2 by omega,show n ≠ 3 by omega,show n ≠ 4 by omega]

theorem quartic_coeff (h : MonicBlock 1 Q) (u : HeadSeries) (n : ℕ) :
    PowerSeries.coeff n (u*headSeries 4 Q) = PowerSeries.coeff n u +
    (if 2 ≤ n then Q.coeff 2 * PowerSeries.coeff (n-2) u else 0) +
    (if 3 ≤ n then Q.coeff 1 * PowerSeries.coeff (n-3) u else 0) +
    (if 4 ≤ n then Q.coeff 0 * PowerSeries.coeff (n-4) u else 0) := by
  rw [quartic_series h,mul_add,mul_add,mul_add,mul_one]
  simp only [← mul_assoc,map_add,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_mul_C,
    mul_comm (Q.coeff _) _]

def mixedRow (F G L : ℝ[X]) (n : ℕ) := PowerSeries.coeff n (mixedSeries F G L)

theorem mixedRow_eq (n : ℕ) :
    mixedRow F G L n = ratioAt F G n - L.coeff (revAt 4 n) := by
  rw [mixedRow,mixedSeries,map_sub,head_coeff,ratioAt]

theorem mixedRow_high (hl : MonicBlock 1 L) {n : ℕ} (hn : 4 < n) :
    mixedRow F G L n = ratioAt F G n := by
  rw [mixedRow_eq,revAt_eq_self_of_lt hn,coeff_eq_zero_of_natDegree_lt (hl.degree.trans_lt hn),
    sub_zero]

theorem MixedShape.entry (h : MixedShape F G H S Q L γ b) (hs : StandardPair F G)
    (n : ℕ) (hn : n < 12) :
    mixedRow F G L n + (if 2 ≤ n then Q.coeff 2*mixedRow F G L (n-2) else 0) +
    (if 3 ≤ n then Q.coeff 1*mixedRow F G L (n-3) else 0) +
    (if 4 ≤ n then Q.coeff 0*mixedRow F G L (n-4) else 0) =
    (if 4 ≤ n then γ*L.coeff (revAt 4 (n-4)) else 0) + (if n=8 then b else 0) := by
  obtain ⟨Z,hz⟩ := h.series hs
  have he := congrArg (PowerSeries.coeff n) hz
  rw [quartic_coeff h.lower,map_add,map_add,PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C_mul,head_coeff,PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_X_pow_mul',ite_eq_right hn.not_ge,add_zero] at he
  exact he

end
end StructureCompetition.PencilSelection
