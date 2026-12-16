import ParityAction

/-! High-readout barrier. Active residual time and the correct-label
    readout gain are nonnegative clocks, even on a reversal step. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def β (S : State) (i : Site) := Mixed.residual eps S i
def R (S : State) := ∑ i ∈ live L (u S), β S i
def G (S : State) := ∑ i ∈ live L (u S), flow S i * g (u S) i
def good (s : ℝ) (S : State) (i : Site) :=
  if s*label i = 1 then β S i * g (u S) i else 0
def P (s : ℝ) (S : State) := ∑ i ∈ live L (u S), good s S i
def Signs (s : ℝ) := s=1 ∨ s= -1
def Align (s : ℝ) (S : State) := Signs s ∧ a S = s*|a S|
def Capped (s : ℝ) (S : State) (t : ℝ) := ∀ i : Site, s*label i = -1 → g (u S) i ≤ t

variable {s η : ℝ} {S : State} {i : Site}

theorem Signs.sq (hs : Signs s) : s*s=1 := by rcases hs with h|h <;> norm_num [h]
theorem Signs.by_site (hs : Signs s) (i : Site) : s*label i = 1 ∨ s*label i = -1 := by
  unfold label
  rcases hs with h|h <;> split <;> norm_num [h]

theorem Align.read (h : Align s S) : s*a S=|a S| := by
  calc
    _ = s*(s*|a S|) := congrArg (s * ·) h.2
    _ = _ := by rw [←mul_assoc,h.1.sq,one_mul]

theorem β_pos (S : State) (i : Site) : 0 < β S i := res_pos input.2.2.1 input.2.2.2.1.le S i
theorem R_nn (S : State) : 0 ≤ R S := sum_nonneg fun i _ => (β_pos S i).le
theorem R_le (S : State) : R S ≤ 1 :=
  res_mass (by decide : 0<L) input.2.2.1 input.2.2.2.1.le S (u S)
theorem R_diss (S : State) : R S ≤ diss S := sum_le_sum fun i _ => flux_lower S i

theorem G_step (η : ℝ) (S : State) : a (update L eps η S) = a S + η * G S := rfl

attribute [local irreducible] live

theorem gate_pos {S : State} {i : Site} (hi : i ∈ live L (u S)) : 0 < g (u S) i :=
  (mem_live (i:=i) (u:=u S)).mp hi

theorem active_margin (h : Align s S) (hi : i ∈ live L (u S)) :
    label i * f S (x i) = (s*label i)*|a S| * g (u S) i := by
  have hv : f S (x i) = a S * g (u S) i := by
    rw [f,Fin.sum_univ_one]
    change a S * max (g (u S) i) 0 = _
    rw [max_eq_left (gate_pos (S:=S) (i:=i) hi).le]
  rw [hv,←mul_assoc,show label i * a S = (s*label i)*|a S| from by
    conv_lhs => rw [h.2]
    ring]

theorem incorrect_lb (h : Align s S) (hi : i ∈ live L (u S)) (hs : s*label i= -1) :
    unitFee ≤ β S i := by
  unfold unitFee β Mixed.residual
  rw [active_margin h hi,hs]
  have hh : exp (-1 * |a S| * g (u S) i) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [mul_nonneg (abs_nonneg (a S)) (gate_pos (S:=S) (i:=i) hi).le]
  exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by
    have hu := weight_lb input.2.2.2.1.le i
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    unfold minWeight at hu
    have hε := input.2.2.1
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ eps/(L:ℝ)^2)])

theorem wrong_mass (h : Align s S) (hw : ¬ Capped s S 0) : unitFee ≤ R S := by
  unfold Capped at hw
  push_neg at hw
  obtain ⟨i,hs,hi⟩ := hw
  have hv := (mem_live (i:=i) (u:=u S)).mpr hi
  exact (incorrect_lb h hv hs).trans (single_le_sum (f:=β S) (fun j _ => (β_pos S j).le) hv)

theorem good_nn (s : ℝ) (S : State) (i : Site) (hi : i ∈ live L (u S)) : 0 ≤ good s S i := by
  unfold good
  split
  · exact mul_nonneg (β_pos S i).le (gate_pos (S:=S) (i:=i) hi).le
  · exact le_rfl

theorem P_nn (s : ℝ) (S : State) : 0 ≤ P s S := sum_nonneg (good_nn s S)

theorem correct_le (h : Align s S) : |a S| * P s S ≤ 1 := by
  unfold P
  rw [mul_sum]
  apply le_trans (b:=∑ i ∈ live L (u S), weight eps i)
  · apply sum_le_sum
    intro i hi
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    by_cases hs : s*label i=1
    · rw [good,if_pos hs,β,Mixed.residual,active_margin h hi,hs,one_mul,←mul_assoc,
        ←mul_div_assoc,div_mul_eq_mul_div]
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|a S| * g (u S) i)) hw.le]
    · rw [good,if_neg hs,mul_zero]
      exact hw.le
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      (weight_pos input.2.2.1 input.2.2.2.1.le i).le)).trans_eq (total_weight (by decide : 0<L) eps)

theorem P_diff (hs : Signs s) (S : State) : s*G S = P s S-P (-s) S := by
  simp only [G,P,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold flow good β
  rcases hs.by_site i with h|h <;>
    simp only [neg_mul,h,neg_neg,if_true,show (-1:ℝ) ≠ 1 by norm_num,if_false] <;>
    linarith [congrArg (fun t => t * Mixed.residual eps S i * g (u S) i) h]

theorem wrong_lower (h : Align s S) (hs : s*label i= -1) (hi : 0 < g (u S) i) :
    unitFee * g (u S) i ≤ P (-s) S := by
  have hv := (mem_live (i:=i) (u:=u S)).mpr hi
  apply le_trans _ (single_le_sum (f:=good (-s) S) (good_nn _ S) hv)
  rw [good,if_pos (by rw [neg_mul,hs,neg_neg])]
  exact mul_le_mul_of_nonneg_right (incorrect_lb h hv hs) hi.le

theorem wrong_upper {t : ℝ} (ht : 0 ≤ t) (h : Capped s S t) : P (-s) S ≤ t * R S := by
  rw [P,R,mul_sum]
  apply sum_le_sum
  intro i _
  rw [good]
  split
  · next hp =>
      rw [neg_mul] at hp
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h i (by linarith)) (β_pos S i).le
  · exact mul_nonneg ht (β_pos S i).le

end MAIS.CoinLine.Parity
