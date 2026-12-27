module

public import LogRank.ForbiddenDepth

/-! The inverse exponent in this construction eventually exceeds
any fixed polynomial in the binary logarithm of the clique size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

open Filter

theorem exponential_gap (a k : ℕ) : ∃ m : ℕ, 0 < m ∧
    ∀ n : ℕ, m ≤ n → 112 * 2^n * (a*(7*n)^k) ≤ 3^n := by
  let c := 112*a*7^k
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ) < 3/2)).const_mul (c:ℝ)
  rw [mul_zero] at h
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨m+1,Nat.succ_pos _,fun n hn => ?_⟩
  have hh : (c:ℝ) * ((n:ℝ)^k / ((3:ℝ)/2)^n) < 1 := hm n (by omega)
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity),lt_div_iff₀ (by positivity)] at hh
  have he : c*n^k*2^n < 3^n := by exact_mod_cast hh
  exact (le_of_eq (by unfold c; ring : 112 * 2^n * (a*(7*n)^k) = c*n^k*2^n)).trans he.le

theorem lower_exponent {r : ℕ} (hN : 0 < N) (hr : r^(3^n) ≤ N^(112*2^n))
    (he : 112*2^n*p ≤ 3^n) : r^p ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by positivity : (3:ℕ)^n ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm p,pow_mul]
  apply (Nat.pow_le_pow_left hr p).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hN he

theorem graph_family (a k : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ N : ℕ, 2^d ≤ N →
      ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
        (bitMatrix g).rank^(a*height d^k) ≤ N ∧ ¬ Clique g d := by
  obtain ⟨m,hm,he⟩ := exponential_gap a k
  refine ⟨forbidden m,fun d hd N hN => ?_⟩
  obtain ⟨n,hn,hu,g,hs,hg,hr,hc⟩ := gap_at hd hm hN
  refine ⟨g,hs,hg,lower_exponent ((Nat.two_pow_pos _).trans_le hN) hr ?_,hc⟩
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hu _))).trans (he n hn)

theorem not_fixed : ¬ FixedClique := by
  rintro ⟨a,k,d₀,_,h⟩
  obtain ⟨b,hb⟩ := graph_family a k
  let d := max d₀ b
  obtain ⟨N,hN,hg⟩ := h d (le_max_left _ _) (2^d)
  obtain ⟨g,hs,hd,hr,hc⟩ := hb d (le_max_right _ _) N hN
  exact hc (hg g hs hd hr)

end LogRank.FourTree
