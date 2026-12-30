module

public import LogRank.BrookFireSplit
public import LogRank.BrookRatesFire
public import LogRank.BrookChainPrice

/-! The whole low-output, heavy-input block has a small rotated norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {Z : Type} [Fintype Z] {D d N : ℕ} {u : Coef Z D} {L s t : ℝ}

def timeW (u : Coef Z D) (N : ℕ) (t : ℝ) (i : Key Z D) :=
  W (bandTime (N+1)) (band u N i) t

def timeV (u : Coef Z D) (N : ℕ) (t : ℝ) (i : Key Z D) := V (band u N i) t

def timeB (u : Coef Z D) (N : ℕ) (t : ℝ) (i : Key Z D) := b (band u N i) t

def timeG (u : Coef Z D) (N : ℕ) (t : ℝ) (i : Key Z D) := g (band u N i) t

theorem timeW_abs (u : Coef Z D) (ht : t ≤ bandTime (N+1)) (i : Key Z D) :
    |timeW u N t i| ≤ 1 := by
  rw [timeW,abs_of_pos (W_pos _ _ _)]
  exact W_le_one _ ht

theorem both_abs (u : Coef Z D) (ht : t ≤ bandTime (N+1)) (i : Key Z D) :
    |timeW u N t i * timeV u N t i| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (show |timeV u N t i| ≤ 1 by rw [timeV,abs_of_pos (V_pos _ _)]; exact V_le_one _ _)).trans
      (timeW_abs u ht _)

theorem screened_key {h : ℕ} (B : BranchMap (Key Z D) h) (a c : Coef Z D) :
    screened B a c =
      diagonal a * B * kronecker (diagonal c)
        (1 : Matrix (Tape (Key Z D) h) (Tape (Key Z D) h) ℝ) := by
  ext o p
  rcases p with ⟨i,x⟩
  rw [screened_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]

theorem reversed_cost (hu : central u) (hd : 0 < d)
    (hs : 1 ≤ s) (hsd : (d:ℝ) ≤ (s^2)^16)
    (ht : t ≤ bandTime (N+1)) (n : ℕ) :
    Cost (Exchange.turn (screened
      (rawInv (changeProduct (Q u)) (timeW u N t) n)
      (below (s^2) (timeG u N t) (fun i => timeW u N t i * timeV u N t i))
      (heavy d (timeB u N t) (fun i => √(timeB u N t i)))))
      (64^(n+1)*2*((d:ℝ)⁻¹)^2) := by
  obtain ⟨C,a,c,ho,hc,ha,han,_,hac⟩ := fire_prices u (one_le_pow₀ hs) hsd ht
  have hw := rawInv_turn hu (timeW_abs u ht) n ho ha hc han
  rw [screened_key]
  refine hw.weaken ?_
  have he : a*c ≤ ((d:ℝ)⁻¹)^2 := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    exact hac
  calc
    _ = 64^(n+1) * (a*c) := by ring
    _ ≤ 64^(n+1) * ((d:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (by positivity) (by norm_num : (1:ℝ) ≤ 2)) (sq_nonneg _)

end Fire
end LogRank.Square.Fast.Brook
