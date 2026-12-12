import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

namespace MF25.EighthNineReal

open Set

/-- The degree-nine eliminant in Horner form. -/
def P (x : ℝ) : ℝ :=
  (((((((((9774288973941187406118 * x
    - 631590246819431116414091) * x
    + 15909416769602560461141694) * x
    - 191101408089708366487039592) * x
    + 947602855642271179584952152) * x
    + 1747765591820111012570043752) * x
    - 43495748627452665155332443700) * x
    + 205108648319413708110549061444) * x
    - 420933151275919765426138856720) * x
    + 327840833337541796423747286584)

theorem continuous_P : Continuous P := by
  unfold P
  fun_prop

noncomputable def lo : Fin 9 → ℝ
  | 0 => -6
  | 1 => 2
  | 2 => 3
  | 3 => 19 / 6
  | 4 => 6
  | 5 => 9
  | 6 => 12
  | 7 => 14
  | 8 => 19

noncomputable def hi : Fin 9 → ℝ
  | 0 => -5
  | 1 => 3
  | 2 => 19 / 6
  | 3 => 16 / 5
  | 4 => 7
  | 5 => 10
  | 6 => 13
  | 7 => 15
  | 8 => 20

private theorem rising {a b : ℝ} (hab : a ≤ b) (ha : P a < 0) (hb : 0 < P b) :
    ∃ x ∈ Ioo a b, P x = 0 :=
  intermediate_value_Ioo hab continuous_P.continuousOn ⟨ha, hb⟩

private theorem falling {a b : ℝ} (hab : a ≤ b) (ha : 0 < P a) (hb : P b < 0) :
    ∃ x ∈ Ioo a b, P x = 0 :=
  intermediate_value_Ioo' hab continuous_P.continuousOn ⟨hb, ha⟩

set_option maxHeartbeats 2000000 in
theorem root_in_each (i : Fin 9) : ∃ x ∈ Ioo (lo i) (hi i), P x = 0 := by
  fin_cases i
  · exact rising (a := (-6)) (b := (-5)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact falling (a := (2)) (b := (3)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact rising (a := (3)) (b := (19 / 6)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact falling (a := (19 / 6)) (b := (16 / 5)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact rising (a := (6)) (b := (7)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact falling (a := (9)) (b := (10)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact rising (a := (12)) (b := (13)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact falling (a := (14)) (b := (15)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])
  · exact rising (a := (19)) (b := (20)) (by norm_num)
      (by norm_num [P]) (by norm_num [P])

/-- A strictly increasing family gives nine distinct real roots. -/
theorem nine_real_roots :
    ∃ x : Fin 9 → ℝ, StrictMono x ∧ ∀ i, x i ∈ Ioo (lo i) (hi i) ∧ P (x i) = 0 := by
  choose x hx using root_in_each
  refine ⟨x, Fin.strictMono_iff_lt_succ.mpr ?_, hx⟩
  intro i
  have hsep : hi i.castSucc ≤ lo i.succ := by
    fin_cases i <;> norm_num [hi, lo, Fin.succ, Fin.castSucc, Fin.castAdd]
    exact le_rfl
  exact ((hx i.castSucc).1.2.trans_le hsep).trans (hx i.succ).1.1

#print axioms continuous_P
#print axioms root_in_each
#print axioms nine_real_roots

end MF25.EighthNineReal
