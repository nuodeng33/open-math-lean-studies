module

public import BudgetAsymptotics.Asymptotic

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


/-- The integer quantities in the first part of the schedule. -/
def S (m : ℕ) : ℕ := 2 * ((2:ℕ)^(tail m))^6
def J (m : ℕ) (i : Fin 8) : ℕ := ⌊size m * (64 * phase m / (table i).cap)⌋₊
def M₀ (m : ℕ) (i : Fin 8) : ℕ := J m i * repeats m i
def A (m : ℕ) (i : Fin 8) : ℕ := S m * repeats m i
def N (i : Fin 8) := ∑ j, (table i).width j
def sumSq (i : Fin 8) := ∑ j, ((table i).width j)^2
def u (i : Fin 8) := (table i).width 6
def template (i : Fin 8) := u i * N i + N i ^ 2 - sumSq i
def n₇ (m : ℕ) (i : Fin 8) := N i * M₀ m i
def U (m : ℕ) (i : Fin 8) := n₇ m i + (depth m - 6)*A m i

lemma S_cast (m : ℕ) : (S m:ℝ) = size m := by
  simp [S,size,grid]

lemma A_cast (m : ℕ) (i : Fin 8) : (A m i:ℝ) = width m i := by
  rw [A,Nat.cast_mul,S_cast,width]

lemma N_cast (i : Fin 8) : (N i:ℝ) = (table i).total := by
  simp [N,Profile.total]

lemma sumSq_cast (i : Fin 8) : (sumSq i:ℝ) = (table i).squares := by
  simp [sumSq,Profile.squares]

lemma template_eq (i : Fin 8) : template i + sumSq i = u i * N i + N i ^ 2 := by
  have h : sumSq i ≤ u i * N i + N i ^ 2 := by
    apply le_add_right
    unfold sumSq N
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [sq]
      exact Nat.mul_le_mul_right _ (profile_width i j).2.1
  exact Nat.sub_add_cancel h

lemma M₀_cast (m : ℕ) (i : Fin 8) :
    (M₀ m i:ℝ) = width m i * fraction m i := by
  have sp := size_pos m
  rw [M₀,Nat.cast_mul]
  change (J m i:ℝ) * (repeats m i:ℝ) = size m * repeats m i * ((J m i:ℝ) / size m)
  field_simp

lemma n₇_cast (m : ℕ) (i : Fin 8) :
    (n₇ m i:ℝ) = width m i * (7 - H₀ m i) := by
  rw [n₇,Nat.cast_mul,N_cast,M₀_cast,H₀,Profile.errorSum_expand]
  ring

lemma U_cast {m : ℕ} (i : Fin 8) (h : 6 ≤ depth m) :
    (U m i:ℝ) = chainBudget m i := by
  rw [U,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,A_cast,n₇_cast,chainBudget,units]
  push_cast
  ring

theorem width_capacity {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) :
    u i * J m i ≤ S m ∧ u i * M₀ m i ≤ A m i := by
  have h := (fraction_bounds hm hi).2.2.2 6
  change (J m i : ℝ)/size m * u i ≤ 1 at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (size_pos m),one_mul, mul_comm, ← S_cast] at h
  have hh : u i * J m i ≤ S m := by exact_mod_cast h
  refine ⟨hh,?_⟩
  rw [M₀,A,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hh

theorem depth_large : ∀ᶠ m : ℕ in atTop, 6 ≤ depth m := by
  filter_upwards [base_large, budget_window, eventually_gt_atTop 0] with m hm hw hm'
  have hl := hw.2.1
  have h := depth_identity hm' (one_pos.trans_le hl)
  have h' := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hl
  have bound : (6:ℝ) ≤ depth m := by
    linarith only [hw.1,h,h',(phase_log_bounds hm).2,hw.2.2.2.2.2.2]
  exact_mod_cast bound

end
end MultiplicationBudget.BudgetAsymptotics.Segment
