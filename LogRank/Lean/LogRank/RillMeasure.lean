module

public import LogRank.RillRead
public import LogRank.BrookReadPhysical

/-! Transport the variable discount through the tensor and chart estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {Z : Type} [Fintype Z] {d N s : ℕ} {f u : Coef Z d}
  {t η ξ L : ℝ} {P : Op Z d}

theorem weighted_tensor {m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^(2*m-1) ≤ ξ^m) (hs : s ≤ d) :
    L^(2*s) * en (tensorRead (pair₁ (concat f f))
      (tint (fun i => W (bandTime (N+1)) (band u N i) t) (letterWord (Q u))) s) ≤
      (2:ℝ)^(16*d)*(ξ/q (1/(m:ℝ)) t) := by
  rw [tensorRead_tint_letterWord]
  exact weighted_read hm hd hl ht₀ ht hn hu hc hf he hp hr hp₀ ha hw hx hb hs

theorem weighted_chart {m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^(2*m-1) ≤ ξ^m) (hs : s ≤ d) :
    L^(2*s) * en (tensorRead (pair₁ (concat f f))
      (tint (fun i => V (band u N i) t)
        (chart (changeProduct (Q u)) d (fun i => W (bandTime (N+1)) (band u N i) t)
          (letterWord (Q u)))) s) ≤
      (2:ℝ)^(28*d)*(ξ/q (1/(m:ℝ)) t) := by
  have hq := q_pos (1/(m:ℝ)) t
  by_cases hs₀ : s = 0
  · subst s
    change L^(2*0) * en (wordReading _ _ 0) ≤ _
    rw [wordReading_zero,pair₁_one,concat_nil,hf,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  rw [show 28*d = 12*d+16*d by omega,pow_add,mul_assoc]
  exact chart_read (letterWord_deep (Q u)) (positive₁_pow Z d) (changeProduct_cost (Q_right u))
    (fun _ => ⟨(W_pos _ _ _).le,W_le_one _ ht⟩) (fun _ => ⟨V_lower _ _,V_le_one _ _⟩)
    hl (by positivity) (pair₁ (concat f f))
    (fun _ _ h => weighted_tensor hm hd hl ht₀ ht hn hu hc hf he hp hr hp₀ ha hw hx hb h)
    s (Nat.one_le_iff_ne_zero.mpr hs₀) hs

end LogRank.Square.Fast.Brook.Rill
