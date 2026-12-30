module

public import LogRank.BrookRatesPrefix

/-! A uniform estimate for the moving chart yields the original scalar pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d N j : ℕ} {f u : Coef Z d} {L X η : ℝ}

theorem rate_boundary (he : 0 < η) (hX : 0 < X) :
    ∃ N : ℕ, 1 ≤ (16:ℝ)^(N+1)*η ∧ 1 ≤ (16:ℝ)^N * √X := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max (1/η) (1/√X)) (by norm_num : (1:ℝ) < 16)
  refine ⟨N,(div_le_iff₀ he).mp ?_,(div_le_iff₀ (Real.sqrt_pos.mpr hX)).mp ?_⟩
  · exact ((le_max_left _ _).trans hN.le).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  exact (le_max_right _ _).trans hN.le

private theorem rate_dot_price {x : ℝ} (hd : 1 ≤ d) (hX : 0 ≤ X)
    (hh : x^2 ≤ 130*((4:ℝ)^d)^2*(√X+4*(2:ℝ)^(12*d)*√X)) :
    |x|^4 ≤ (2:ℝ)^(52*d)*X := by
  have h : x^2 ≤ 2^(26*d)*√X := by
    have hp : 130*(1+4*(2:ℝ)^(12*d)) ≤ 2^(22*d) := by
      apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 10+12*d ≤ 22*d by omega))
      rw [pow_add]
      linarith only [one_le_pow₀ (n := 12*d) (by norm_num : (1:ℝ) ≤ 2)]
    apply hh.trans
    rw [show 26*d = 22*d+4*d by omega,pow_add,pow_mul (2:ℝ) 4 d,
      show (2:ℝ)^4 = 4^2 by norm_num,← pow_mul (4:ℝ) 2 d,Nat.mul_comm 2 d,pow_mul (4:ℝ) d 2]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) (Real.sqrt_nonneg _))
    exact le_of_eq (by ring)
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans_eq
  rw [mul_pow,Real.sq_sqrt hX,← pow_mul,show 26*d*2 = 52*d by omega]

theorem weighted_recover (hd : 1 ≤ d) (hl : 1 ≤ L) (hf : en f ≤ 1) (hu : en u ≤ 1)
    (hc : central u) (hz : f (empty Z d) = 0) (he : 0 < η) (hX : 0 < X)
    (hh : ∀ N : ℕ, 1 ≤ (16:ℝ)^(N+1)*η → ∀ t, 0 ≤ t → t ≤ bandTime (N+1) →
      ∀ n, 1 ≤ n → n ≤ d → q t *
        (L^(2*n) * en (tensorRead (pair₁ f)
          (tint (fun i => V (band u N i) t)
            (chart (changeProduct (Q u)) d (fun i => W (bandTime (N+1)) (band u N i) t)
              (letterWord (Q u)))) n))^2 ≤ X) :
    |f ⬝ᵥ u|^4 ≤ (2:ℝ)^(52*d)*X := by
  obtain ⟨N,hn,hN⟩ := rate_boundary he hX
  apply rate_dot_price hd hX.le
  apply Arc.dot_bound (N := N) _ hf hu hz (by positivity) (Real.sqrt_pos.mpr hX) hN
  intro j hj
  rw [show (16:ℝ)^j * (4 * 2^(12*d) * √X) =
    4 * (2^(12*d) * (16^j * √X)) by ring]
  apply band_prefix_chart hd hc hl (by positivity) hj
  intro n hn' hd'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow ((16:ℝ)^j),Real.sq_sqrt hX.le]
  have ha := hh N hn (bandTime j) (bandTime_nonneg _)
    (bandTime_mono (Nat.le_succ_of_le hj)) n hn' hd'
  apply le_trans (le_mul_of_one_le_left (sq_nonneg _) (q_band j))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

end LogRank.Square.Fast.Brook
