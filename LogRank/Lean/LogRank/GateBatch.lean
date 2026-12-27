module

public import LogRank.GateInfluence

/-! An elementary exponential bound, with a factor four for
each leaf that need not have a fresh random bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

theorem half_power {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) (h : 2*n*x ≤ 1) :
    (1+x)^n ≤ 2 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : x ≤ 1 := by nlinarith only [h,hp,hx]
  have he := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -x) n
  have hl : 1 ≤ 2*(1 - x)^n := by rw [sub_eq_add_neg]; linarith
  have ht := mul_le_mul_of_nonneg_left hl (pow_nonneg (by positivity : 0 ≤ 1+x) n)
  have hk : ((1+x)*(1-x))^n ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by nlinarith)
  rw [mul_pow] at hk
  nlinarith only [ht,hk]

theorem whole_power (hn : 0 < n) : (1+(n:ℝ)⁻¹)^n ≤ 4 := by
  let x := (n:ℝ)⁻¹/2
  have hp := half_power (x := x) (by unfold x; positivity) hn
    (by unfold x; apply le_of_eq; field_simp)
  have he : 1+(n:ℝ)⁻¹ ≤ (1+x)^2 := by unfold x; nlinarith only [sq_nonneg (n:ℝ)⁻¹]
  apply (pow_le_pow_left₀ (by positivity) he n).trans
  rw [← pow_mul,Nat.mul_comm 2,pow_mul]
  exact (pow_le_pow_left₀ (by unfold x; positivity) hp 2).trans_eq (by norm_num)

def accepts (u : Leaf n → Bool → Bool) (z : Leaf n → Bool) : ℝ :=
  if tree n (fun k => u k (z k)) then 1 else 0

theorem acceptance (u : Leaf n → Bool → Bool) : 2*avg (accepts u) = 1+bias u := by
  have h (z : Leaf n → Bool) :
      2*accepts u z = 1 + sign (tree n (fun k => u k (z k))) := by
    unfold accepts sign
    split <;> norm_num
  rw [avg,← mul_div_assoc,mul_sum]
  simp only [h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,add_div]
  rw [div_self (by positivity)]
  rfl

theorem batch (u : Leaf n → Bool → Bool) (B : Finset (Leaf n))
    (h : ∀ i ∉ B, u i = id) :
    avg (accepts u) ≤ (1+(3^n:ℝ)⁻¹)^B.card / 2 := by
  have hv (i : Leaf n) : |avg (fun b => sign (u i b))| ≤ if i ∈ B then (1:ℝ) else 0 := by
    by_cases he : i ∈ B
    · rw [ite_eq_left he,avg,Fintype.sum_bool,Fintype.card_bool]
      cases h₁ : u i true <;> cases h₂ : u i false <;> norm_num [sign]
    rw [ite_eq_right he,h i he]
    norm_num [avg,Fintype.sum_bool,sign]
  have hm := (influence u).trans (sum_le_sum (s := univ) (fun i _ => hv i))
  rw [sum_boole,filter_mem_eq_inter,univ_inter] at hm
  have hs : bias u ≤ B.card * (3^n:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,acceptance]
  exact (add_le_add_right hs 1).trans
    (one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) _)

end LogRank.FourTree
