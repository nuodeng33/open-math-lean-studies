module
public import ShellDepth
public import BinomialLogs
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
noncomputable section
def shellDelta (s r : ℕ) : ℝ := r/(32*(s:ℝ))
def shellJ (δ : ℝ) : ℕ := ⌈8/δ*log (8/δ)⌉₊
/-- The numerical (second) inequality of (6), for the exact manuscript values
and all admissible integer s,r. The combinatorial probability bound is separate. -/
theorem shell_failure_constant {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s) :
    let δ := shellDelta s r
    let m := shellJ δ * s
    ((m+2*s).choose (s-1) : ℝ) * (1-δ)^(m-s+1) < exp (-10*s) := by
  let δ := shellDelta s r
  let A:ℝ:=8/δ
  let L:=log A
  let J:=shellJ δ
  let m:=J*s
  have hs : 0<s := by omega
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hr2 : (2:ℝ)*r≤s := by exact_mod_cast hrs
  have hδ : 0<δ := by dsimp [δ,shellDelta];positivity
  have hd : δ≤1/64 := by
    dsimp [δ,shellDelta];apply (div_le_iff₀ (by positivity)).mpr;linarith
  have hA : (32:ℝ)≤A := (le_div_iff₀ hδ).mpr (by linarith)
  have hA' : 0<A := by linarith
  have hL : 2<L := by
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at ht
    have hz := log_le_log (by norm_num : (0:ℝ)<32) hA
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow] at hz
    dsimp [L];norm_num at hz;linarith
  have hAL : 3≤A*L := by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hL) hA'.le]
  have hj0 : A*L ≤ (J:ℝ) := Nat.le_ceil _
  have hj1 : (J:ℝ)<A*L+1 := Nat.ceil_lt_add_one (by linarith)
  have hj2 : (1:ℕ)≤J := by exact_mod_cast (show (1:ℝ)≤J by linarith)
  have hJ : (0:ℝ)<(J:ℝ)+2 := by positivity
  have h2L : 2*L ≤ A := by
    have h := log_le_sub_one_of_pos (show 0<A/2 by positivity)
    rw [Real.log_div hA'.ne' (by norm_num)] at h
    have ht := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    dsimp [L];linarith
  have hJbound : log ((J:ℝ)+2) ≤ 2*L := by
    have h : (J:ℝ)+2≤A*(2*L) := by linarith
    have he := log_le_log hJ h
    rw [Real.log_mul hA'.ne' (by positivity)] at he
    have hx:=log_le_log (show 0<2*L by linarith) h2L
    dsimp [L] at *;linarith
  have hδJ : 8*L - 1 ≤ δ*((J:ℝ)-1) := by
    have h8 : δ*A = 8 := by dsimp [A];field_simp
    have h := mul_le_mul_of_nonneg_left hj0 hδ.le
    rw [←mul_assoc,h8] at h;linarith
  have hmge : s≤m := Nat.le_mul_of_pos_left _ hj2
  let n := m+2*s
  have hns : s≤n := by dsimp only [n];omega
  have hn : (n:ℝ) = ((J:ℝ)+2)*s := by dsimp only [n,m];push_cast;ring
  have hchoose : (n.choose (s-1):ℝ) ≤ (exp 1*((J:ℝ)+2))^s := by
    have h := Real.sum_choose_le_exp_pow hns
    rw [hn] at h
    rw [show exp 1 / s * (((J:ℝ)+2)*s) = exp 1*((J:ℝ)+2) by field_simp] at h
    apply le_trans _ h
    exact single_le_sum (f:=fun k => (n.choose k:ℝ)) (fun k _ => by positivity)
      (mem_range.mpr (by omega : s-1<s+1))
  have hpow := pow_le_pow_left₀ (show 0≤1-δ by linarith)
    (show 1-δ≤exp (-δ) by linarith [Real.add_one_le_exp (-δ)]) (m-s+1)
  rw [←exp_natCast_mul] at hpow
  have hne : ((m-s+1:ℕ):ℝ) = ((J:ℝ)-1)*s+1 := by
    rw [Nat.cast_add,Nat.cast_sub hmge,Nat.cast_one];dsimp only [m];push_cast;ring
  have hh := mul_le_mul hchoose hpow (pow_nonneg (by linarith) _) (by positivity)
  change (n.choose (s-1):ℝ)*(1-δ)^(m-s+1)<exp (-10*s)
  apply lt_of_le_of_lt hh
  rw [←Real.exp_log hJ,←Real.exp_add,←exp_natCast_mul,←exp_add, hne,exp_lt_exp]
  have hA1 := mul_le_mul_of_nonneg_right hJbound hs'.le
  have hA2 := mul_le_mul_of_nonneg_right hδJ hs'.le
  have hA3 := mul_lt_mul_of_pos_right hL hs'
  nlinarith only [hA1,hA2,hA3,hδ]
end
end StructureCompetition.Angular.WeightedCube
