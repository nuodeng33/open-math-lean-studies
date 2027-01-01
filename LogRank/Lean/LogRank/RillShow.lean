module

public import LogRank.RillMeasure
public import LogRank.RillRecover
public import LogRank.BrookReadShow

/-! Convert both boundary estimates to the same field at every observation time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {Z : Type} [Fintype Z] {d N : ℕ} {f u : Coef Z d}
  {t η ξ L X : ℝ} {P : Op Z d}

theorem weighted_show {m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^(2*m-1) ≤ ξ^m) :
    q (1/(m:ℝ)) t * sqMean d (showAt d (pair₁ (concat f f)) ((√(d:ℝ)*L) •
      tint (fun i => V (band u N i) t)
        (chart (changeProduct (Q u)) d (fun i => W (bandTime (N+1)) (band u N i) t)
          (letterWord (Q u)))) 1) ≤ (2:ℝ)^(31*d)*ξ := by
  have hs : (√(d:ℝ)*L)^2 ≤ 1*d*L^2 := by rw [mul_pow,Real.sq_sqrt (by positivity),one_mul]
  have hh := showAt_tensor_upper (by norm_num) hs
    (fun _ h => weighted_chart hm hd hl ht₀ ht hn hu hc hf he hp hr hp₀ ha hw hx hb h)
  apply (mul_le_mul_of_nonneg_left hh (q_pos (1/(m:ℝ)) t).le).trans
  rw [mul_left_comm,mul_left_comm (q (1/(m:ℝ)) t),mul_div_cancel₀ _ (q_pos (1/(m:ℝ)) t).ne',
    show 31*d = 3*d+28*d by omega,pow_add,pow_mul (2:ℝ) 3 d,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity)

theorem weighted_recover_show {m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ L) (hf : en f ≤ 1) (hu : en u ≤ 1)
    (hc : central u) (hz : f (empty Z d) = 0) (he : 0 < η) (hX : 0 < X)
    (hh : ∀ N : ℕ, 1 ≤ (16:ℝ)^(N+1)*η → ∀ t, 0 ≤ t → t ≤ bandTime (N+1) →
      let F := showAt d (pair₁ f) ((√(d:ℝ)*L) •
        tint (fun i => V (band u N i) t)
          (chart (changeProduct (Q u)) d (fun i => W (bandTime (N+1)) (band u N i) t)
            (letterWord (Q u)))) 1
      q (1/(m:ℝ)) t * sqMean d (F*F) ≤ X) :
    |f ⬝ᵥ u|^4 ≤ (2:ℝ)^(52*d)*X := by
  apply weighted_recover hm hd hl hf hu hc hz he hX
  intro N hn t ht₀ ht n _ hn'
  have hs : (d:ℝ)*L^2 ≤ (√(d:ℝ)*L)^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_trans _ (hh N hn t ht₀ ht)
  exact mul_le_mul_of_nonneg_left (showAt_tensor_square hs _ _ n hn') (q_pos (1/(m:ℝ)) t).le

end LogRank.Square.Fast.Brook.Rill
