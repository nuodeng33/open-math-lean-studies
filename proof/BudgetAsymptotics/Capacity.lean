module

public import BudgetAsymptotics.Lengths

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


theorem fit_template {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i)
    (hs : 256 ≤ size m) :
    1 ≤ fraction m i * (table i).total ∧
    2 * fraction m i * (table i).total + 1 ≤ fraction m i * (table i).cap := by
  obtain ⟨hc,hc',hn,hn',hl,hr⟩ := profile_bounds i
  obtain ⟨_,_,he,_⟩ := fraction_bounds hm hi
  let x := 64 * left i / (table i).cap
  have hp : 0 < x := pos_of_mul_pos_left (lt_trans (by norm_num) hl) hn.le
  have hq : 0 < ((table i).cap:ℝ) - 2 * (table i).total :=
    pos_of_mul_pos_right (lt_trans (by norm_num) hr) hp.le
  have hu : ((table i).cap:ℝ) ≤ 256 := by exact_mod_cast hc'
  have hx : x ≤ 64 * phase m / (table i).cap :=
    div_le_div_of_nonneg_right (by linarith only [hi.1]) (by positivity)
  have hy : (1:ℝ) / size m ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) hs
  have hv : x - fraction m i ≤ 1/256 := by linarith
  have hn'' := mul_le_mul_of_nonneg_right hv hn.le
  have hq' := mul_le_mul_of_nonneg_right hv hq.le
  change 3 < x * (table i).total at hl
  change 6 < x * ((table i).cap - 2*(table i).total) at hr
  exact ⟨by linarith only [hl,hn'',hn'], by linarith only [hr, hq', hu, hn]⟩

theorem first_bounds {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i)
    (hs : 256 ≤ size m) :
    A m i ≤ n₇ m i ∧ 2*n₇ m i + A m i ≤ (table i).cap * M₀ m i := by
  obtain ⟨h₁,h₂⟩ := fit_template hm hi hs
  have hw : 0 ≤ width m i := by rw [← A_cast]; positivity
  have h₁' := mul_le_mul_of_nonneg_left h₁ hw
  have h₂' := mul_le_mul_of_nonneg_left h₂ hw
  have lo : (A m i:ℝ) ≤ n₇ m i := by
    rw [n₇,Nat.cast_mul,A_cast,N_cast,M₀_cast]
    linarith
  have hi' : 2*(n₇ m i:ℝ)+A m i ≤ (table i).cap * (M₀ m i:ℝ) := by
    rw [n₇,Nat.cast_mul,A_cast,N_cast,M₀_cast]
    linarith
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi'⟩

theorem step_bound {n a c : ℕ} (ha : a ≤ n) (hc : 2*n+a ≤ c) (k : ℕ) :
    stepWidth n a k ≤ c * 2^k := by
  induction k with
  | zero => simpa [stepWidth] using hc
  | succ k ih =>
    have he : stepWidth n a (k+1) = stepWidth n a k + 2*a := by unfold stepWidth; ring
    rw [he,pow_succ,← Nat.mul_assoc]
    unfold stepWidth at ih ⊢
    omega

def capacity (m : ℕ) (i : Fin 8) := (table i).cap * M₀ m i * 2^(depth m - 6)

lemma cap_width {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) :
    ((table i).cap:ℝ) * M₀ m i ≤ 64 * phase m * width m i := by
  have h := (fraction_bounds hm hi).2.1
  have hc := (profile_bounds i).1
  have he := (le_div_iff₀ (by positivity : 0 < ((table i).cap:ℝ))).mp h
  have hw : 0 ≤ width m i := by rw [← A_cast]; positivity
  rw [M₀_cast]
  linarith only [mul_le_mul_of_nonneg_right he hw]

theorem cap_upper {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i)
    (hd : 6 ≤ depth m) :
    2 * (capacity m i : ℝ) * inflation m ≤ width m i * m * level m := by
  have he : 64 * phase m * 2 ^ (depth m - 6) * 2 * inflation m = (m:ℝ) * level m := by
    have hp : 0 < inflation m := by unfold inflation rootLevel; positivity
    have hpow : (2:ℝ)^(depth m+1) = 2^(depth m-6) * 64 * 2 := by
      rw [pow_succ,show (64:ℝ)=2^6 by norm_num,←pow_add,Nat.sub_add_cancel hd]
    rw [phase,hpow]
    field_simp
  have hp : 0 < inflation m := by unfold inflation rootLevel; positivity
  rw [capacity,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right (cap_width hm hi)
    (show 0 ≤ (2:ℝ) ^ (depth m-6) * 2 * inflation m by positivity)
  linarith only [h₁,congrArg (width m i * ·) he]

end
end MultiplicationBudget.BudgetAsymptotics.Segment
