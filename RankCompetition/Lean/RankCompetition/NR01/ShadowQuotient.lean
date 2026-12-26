module

public import RankCompetition.NR01.ShadowLinear

/-!
# A bound for two slack ratios on opposite sides of a single row
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Real

variable [NeZero n] {e i j : Fin n}

def ratio (e j : Fin n) := slack n (e+1) j / slack n e j

theorem pos_index (hn : 3 ≤ n) : 0 < slack n e j ↔ 2 ≤ (j-e).val := by
  have hNZ : 0 < slack n e j ↔ slack n e j ≠ 0 := by
    constructor
    · exact fun h => h.ne'
    exact fun h => ((upper n hn).nonneg _ _).lt_of_ne h.symm
  rw [hNZ,ne_eq,zero_at hn,incidentAt]
  have h0 : j = e ↔ (j-e).val = 0 := by
    rw [← sub_eq_zero,Fin.ext_iff,Fin.val_zero]
  have h1 : j = e+1 ↔ (j-e).val = 1 := by
    rw [← show (1:Fin n).val = 1 by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)],
      ← Fin.ext_iff,sub_eq_iff_eq_add,add_comm (1:Fin n)]
  rw [h0,h1]
  omega

theorem before_step (hn : 3 ≤ n) (hj : 0 < slack n e j) :
    (j-1-e).val+1 = (j-e).val := by
  have hp := (pos_index hn).mp hj
  rw [show j-1-e = j-(e+1) by abel]
  exact back_dist hn (by omega)

theorem ratio_mono (hn : 3 ≤ n) (hi : 0 < slack n e i)
    (hj : 0 < slack n e j) (h : (i-e).val ≤ (j-e).val) :
    ratio e i ≤ ratio e j := by
  suffices aux : ∀ m, ∀ x : Fin n, (x-e).val = m → 0 < slack n e x →
      (i-e).val ≤ m → ratio e i ≤ ratio e x from aux _ j rfl hj h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hx hpos he
    by_cases h' : (i-e).val = m
    · have eq : i = x := sub_left_inj.mp (Fin.ext (h'.trans hx.symm))
      rw [eq]
    have hstep := before_step hn hpos
    have hi' := (pos_index hn).mp hi
    have hx' : 0 < slack n e (x-1) := (pos_index hn).mpr (by omega)
    apply (ih _ (by omega : (x-1-e).val < m) (x-1) rfl hx' (by omega)).trans
    unfold ratio
    rw [div_le_div_iff₀ hx' hpos,mul_comm (slack n (e+1) (x-1))]
    simpa only [sub_add_cancel] using order_pair hn e (x-1)

theorem defect (e : Fin n) :
    slack n (e+1) e = 2*cos (theta n)*(1-cos (2*theta n)) := by
  have h := trace_slack (e-1) e
  rw [sub_add_cancel] at h
  have he (x : Fin n) : slack n x (x+1) = 0 := by
    rw [angle_slack,column_change]
    rw [show ray x + 2*theta n - (ray x + theta n) = theta n by ring,sub_self]
  have he' : slack n (e-1) e = 0 := by simpa using he (e-1)
  have hz : slack n e e = 0 := by
    rw [angle_slack,show ray e-(ray e+theta n) = -theta n by ring,cos_neg,sub_self]
  rw [he',hz,zero_add,mul_zero,sub_zero] at h
  exact h

theorem ratio_balance (e j : Fin n) (hj : 0 < slack n e j) (hp : 0 < slack n e (j-1)) :
    slack n (e-1) j / slack n e j + ratio e (j-1) = 2 * cos (2*theta n) := by
  have h := trace_slack (e-1) j
  rw [sub_add_cancel,← defect e] at h
  have he := side_minor e (j-1)
  have hstep : slack n (e+1) j = slack n e (j-1) := by simpa using (step_slack e (j-1)).2.2
  rw [sub_add_cancel] at he
  rw [hstep] at h
  rw [ratio,div_add_div _ _ hj.ne' hp.ne',(div_eq_iff (mul_ne_zero hj.ne' hp.ne'))]
  linear_combination slack n e (j-1) * h + he

theorem ratio_bound (hn : 3 ≤ n) (hi : 0 < slack n e i) (hj : 0 < slack n e j)
    (hlt : ratio e i < ratio e j) :
    slack n (e-1) j / slack n e j + ratio e i ≤ 2 * cos (2*theta n) := by
  have he : (i-e).val < (j-e).val :=
    lt_of_not_ge fun h => hlt.not_ge (ratio_mono hn hj hi h)
  have := (pos_index hn).mp hi
  have := before_step hn hj
  have hp : 0 < slack n e (j-1) := (pos_index hn).mpr (by omega)
  rw [← ratio_balance e j hj hp]
  exact add_le_add_right (ratio_mono hn hi hp (by omega)) _

end RankCompetition.NR01.Odd.Cubic
