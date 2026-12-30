module

public import LogRank.BrookRatesRead
public import LogRank.BrookReadPhysical

/-! Transfer the physical measurement into the moving chart without a loss in time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d N s : ℕ} {f u : Coef Z d}
  {t η ξ L : ℝ} {P : Op Z d}

theorem weighted_tensor (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^255 ≤ ξ^128) (hs : s ≤ d) :
    L^(2*s) * en (tensorRead (pair₁ (concat f f))
      (tint (fun i => W (bandTime (N+1)) (band u N i) t) (letterWord (Q u))) s) ≤
      (2:ℝ)^(16*d)*(ξ/q t) := by
  rw [tensorRead_tint_letterWord]
  exact weighted_read hd hl ht₀ ht hn hu hc hf he hp hr hp₀ ha hw hx hb hs

theorem weighted_chart (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^255 ≤ ξ^128) (hs : s ≤ d) :
    L^(2*s) * en (tensorRead (pair₁ (concat f f))
      (tint (fun i => V (band u N i) t)
        (chart (changeProduct (Q u)) d (fun i => W (bandTime (N+1)) (band u N i) t)
          (letterWord (Q u)))) s) ≤
      (2:ℝ)^(28*d)*(ξ/q t) := by
  have hq := q_pos t
  by_cases hs₀ : s = 0
  · subst s
    change L^(2*0) * en (wordReading _ _ 0) ≤ _
    rw [wordReading_zero,pair₁_one,concat_nil,hf,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  rw [show 28*d = 12*d+16*d by omega,pow_add,mul_assoc]
  exact chart_read (letterWord_deep (Q u)) (positive₁_pow Z d) (changeProduct_cost (Q_right u))
    (fun _ => ⟨(W_pos _ _ _).le,W_le_one _ ht⟩) (fun _ => ⟨V_lower _ _,V_le_one _ _⟩)
    hl (by positivity) (pair₁ (concat f f))
    (fun _ _ h => weighted_tensor hd hl ht₀ ht hn hu hc hf he hp hr hp₀ ha hw hx hb h)
    s (Nat.one_le_iff_ne_zero.mpr hs₀) hs

theorem weighted_measure (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^255 ≤ ξ^128) :
    q t * wordMeasure d L (tint (fun i => V (band u N i) t)
        (chart (changeProduct (Q u)) d (fun i => W (bandTime (N+1)) (band u N i) t)
          (letterWord (Q u)))) (pair₁ (concat f f)) ≤ (2:ℝ)^(29*d)*ξ := by
  have hq := q_pos t
  have hh := wordMeasure_le (pair₁ (concat f f))
    (fun _ h => weighted_chart hd hl ht₀ ht hn hu hc hf he hp hr hp₀ ha hw hx hb h)
  apply (mul_le_mul_of_nonneg_left hh hq.le).trans
  have hpow : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  rw [show 29*d = d+28*d by omega,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (by positivity : (0:ℝ) ≤ 2^(28*d))) hx.le)
  exact le_of_eq (by field_simp)

end LogRank.Square.Fast.Brook
