module

public import LogRank.BrookRatesMeasure
public import LogRank.ArcBandDot

/-! At the time of a band, its entire prefix is visible in the moving chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d N j : ℕ} {f u : Coef Z d} {L X : ℝ}

theorem band_prefix_weight (u : Coef Z d) (N j : ℕ) (x : Coef Z d) :
    en ((prefixBand (band u N) j)ᵀ *ᵥ x) ≤ 4 * en ((bandDial u N (bandTime j))ᵀ *ᵥ x) := by
  simp only [en_sum,prefixBand,bandDial,diagonal_transpose,mulVec_diagonal,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : band u N i ≤ j
  · rw [ite_eq_left hi,one_mul,mul_pow,← mul_assoc]
    apply le_mul_of_one_le_left (sq_nonneg _)
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (W_at_band (bandTime (N+1)) hi) 2
    linarith only [he]
  rw [ite_eq_right hi,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem band_prefix_read (f : Coef Z d) (hu : central u) (hj : j ≤ N) :
    en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ f) ≤
      4 * en (tensorRead (pair₁ f) (tint
        (fun i => W (bandTime (N+1)) (band u N i) (bandTime j)) (letterWord (Q u))) 1) := by
  rw [tensorRead_tint_letterWord,read_first]
  have h := band_prefix_weight u N j ((letter (Q u))ᵀ *ᵥ f)
  rw [mulVec_mulVec,mulVec_mulVec,← transpose_mul,← transpose_mul,letter_prefix hu hj,
    transpose_mul,← mulVec_mulVec] at h
  apply le_trans _ h
  have he := cost_one (Q_short u) ((Q u)ᵀ *ᵥ (Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ f)
  rwa [mulVec_mulVec,Q_left,one_mulVec,one_mul] at he

theorem band_prefix_chart (hd : 1 ≤ d) (hu : central u) (hl : 1 ≤ L) (hX : 0 ≤ X)
    (hj : j ≤ N) (hh : ∀ n, 1 ≤ n → n ≤ d →
      L^(2*n) * en (tensorRead (pair₁ f)
        (tint (fun i => V (band u N i) (bandTime j))
          (chart (changeProduct (Q u)) d
            (fun i => W (bandTime (N+1)) (band u N i) (bandTime j))
            (letterWord (Q u)))) n) ≤ X) :
    en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ f) ≤ 4 * ((2:ℝ)^(12*d)*X) := by
  apply (band_prefix_read f hu hj).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (le_mul_of_one_le_left (en_nn _) (one_le_pow₀ (n := 2*1) hl))
  exact unchart_read (letterWord_deep (Q u)) (positive₁_pow Z d)
    (changeProduct_cost (Q_right u))
    (fun _ => ⟨(W_pos _ _ _).le,W_le_one _ (bandTime_mono (Nat.le_succ_of_le hj))⟩)
    (fun _ => ⟨V_lower _ _,V_le_one _ _⟩) hl hX (pair₁ f) hh 1 le_rfl hd

end LogRank.Square.Fast.Brook
