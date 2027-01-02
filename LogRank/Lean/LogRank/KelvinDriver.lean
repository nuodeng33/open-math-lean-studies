module

public import LogRank.KelvinBase

/-! The quadratic driver inequality and its same-field square transfer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

theorem rate_load (β : I → ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1/4) (d : ℕ) (t : ℝ)
    (F : FieldOf I) :
    load d (fun i => g (β i) t) F / 2 ≤
      load d (fun i => b (β i) t) F + load d (fun i => rate c (β i) t) F := by
  rw [load,load,load,← sum_add_distrib,sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (rate_lower hc hc' _ _) (sqMean_nn _)

theorem Perturb.lower (h : Perturb M d r T β c t ε) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hc' : c ≤ 1/4) (he : ε ≤ 1/8) (hf : Within d F) :
    -ε * sqMean d F + (1/4) * load d (fun i => g (β i) t) F ≤
      bracket d F (drive M d r T β c t F) := by
  have hb := (abs_le.mp (h F hf)).1
  rw [bracket_sub_right,Driver.count_pair _ hf hd] at hb
  rw [drive,driver,bracket_add_right,Driver.count_pair _ hf hd]
  have hn := Driver.load_nn d (fun i => (g_pos (β i) t).le) F
  linarith only [hb,rate_load β hc hc' d t F,mul_le_mul_of_nonneg_right he hn,hn]

theorem Perturb.quadratic (h : Perturb M d r T β c t ε) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hc' : c ≤ 1/4) (he : ε ≤ 1/8) (hf : Within d F) :
    load d (fun i => g (β i) t) F / 2 - 2*ε * sqMean d F ≤
      2 * bracket d F (drive M d r T β c t F) := by
  linarith only [h.lower hd hc hc' he hf]

theorem Perturb.quartic (h : Perturb M d r T β c t ε) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hc' : c ≤ 1/4) (he : ε ≤ 1/8)
    (hf : Within k F) (hk : k+k ≤ d) :
    load d (fun i => g (β i) t) (F*F) / 2 - 8*ε * sqMean d (F*F) ≤
      4 * bracket d (F*F) (F * drive M d r T β c t F) := by
  have hm (Q : FieldOf I) (hq : Within k Q) := h.lower hd hc hc' he (hq.mono (by omega))
  unfold drive at hm ⊢
  have hw := Driver.square_lower hf hd hk hm
  linarith only [hw]

end LogRank.Kelvin
