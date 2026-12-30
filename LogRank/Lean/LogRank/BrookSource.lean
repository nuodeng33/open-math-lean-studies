module

public import LogRank.BrookSourceOuter

/-! The mixed source is controlled purely by weighted occupation of the square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

theorem source_within {p : FieldOf I} (hp : Within k p)
    (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v β : I → ℝ) (o : I) :
    Within ((k-1)+(k-1)) (source M d r w v β p o) := by
  unfold source couple
  apply Within.smul
  apply Within.sum
  intro i _
  apply Within.sum
  intro j _
  exact ((SourceProof.degree_surge hp M d r w v β i).mul
    (SourceProof.degree_lift hp M d r v j)).smul _

variable {Z : Type} [Fintype Z] {D N : ℕ} {u : Coef Z D} {t L : ℝ}
    {p : FieldOf (Key Z D)}

theorem source_cost (hu : central u) (hd : 1 ≤ d) (hk : k+k ≤ d)
    (hp : Within k p) (hL : 32 ≤ L) (hT : t ≤ bandTime (N+1)) :
    vsq d (source (changeProduct (Q u)) d (√(d:ℝ)*L)
       (fun i => W (bandTime (N+1)) (band u N i) t)
       (fun i => V (band u N i) t)
       (fun i => b (band u N i) t) p) ≤
      ((2:ℝ)^29/L^2) * load d (fun i => g (band u N i) t) (p*p) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hr : 1024 * (d:ℝ) ≤ (√(d:ℝ)*L)^2 := by
    rw [mul_pow, sq_sqrt hd'.le, mul_comm (1024:ℝ)]
    exact mul_le_mul_of_nonneg_left ((show (1024:ℝ) = 32^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) hL _)) hd'.le
  have hw (i : Key Z D) : |W (bandTime (N+1)) (band u N i) t| ≤ 1 := by
    rw [abs_of_pos (W_pos _ _ _)]
    exact W_le_one _ hT
  refine (SourceProof.source_basic hp hk hr (by positivity)
    (changeProduct_cost (Q_right u)) hw
    (fun i => V_lower (band u N i) t) (fun i => b_pos (band u N i) t)
    (fun i => b_le (band u N i) t) (fun i => b_le_g (band u N i) t)
    (fun i => W_loss _ _ _) (couple_le hu hT d)).trans_eq ?_
  rw [mul_pow, sq_sqrt hd'.le]
  field_simp

theorem source_small (hu : central u) (hd : 1 ≤ d) (hk : k+k ≤ d)
    (hp : Within k p) (hL : 2^145 ≤ L) (hT : t ≤ bandTime (N+1)) :
    vsq d (source (changeProduct (Q u)) d (√(d:ℝ)*L)
       (fun i => W (bandTime (N+1)) (band u N i) t)
       (fun i => V (band u N i) t)
       (fun i => b (band u N i) t) p) ≤
      load d (fun i => g (band u N i) t) (p*p) / 2^260 := by
  have hl : 32 ≤ L := le_trans (by norm_num) hL
  have hc : (2:ℝ)^29/L^2 ≤ ((2:ℝ)^260)⁻¹ := by
    have hl' : 0 < L := lt_of_lt_of_le (by norm_num) hl
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by decide : 29+260 ≤ 145*2)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hL 2)
  refine (source_cost hu hd hk hp hl hT).trans ?_
  rw [div_eq_inv_mul (load _ _ _)]
  exact mul_le_mul_of_nonneg_right hc (SourceProof.load_nn (fun _ => (g_pos _ _).le) _ _)

theorem source_le (hu : central u) (hk : 1 ≤ k) (hd : k+k=d)
    (hp : Within k p) (hL : 2^160 ≤ L) (_ht : 0 ≤ t) (hT : t ≤ bandTime (N+1)) :
    vsq d (source (changeProduct (Q u)) d (√(d:ℝ)*L)
       (fun i => W (bandTime (N+1)) (band u N i) t)
       (fun i => V (band u N i) t)
       (fun i => b (band u N i) t) p) ≤
      (load d (fun i => g (band u N i) t) (p*p) + sqMean d (p*p)) / 2^260 := by
  refine (source_small hu (by omega : 1 ≤ d) hd.le hp
    ((pow_le_pow_right₀ (by norm_num) (by decide : 145 ≤ 160)).trans hL) hT).trans ?_
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sqMean_nn _)) (by positivity)

end LogRank.Square.Fast.Brook
