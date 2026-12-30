module

public import LogRank.ArcSwapScale

/-! The price of a new unresolved pair absorbs one enlargement of the array,
one dummy variable and the common change of scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {M : ℝ → Rect Z d U} {Q : ℝ → Rect Z d V}

theorem weight_nn (d : ℕ) (r : ℝ) : 0 ≤ Weight d r := by
  unfold Weight
  positivity

private theorem pay {x y : ℝ} (hy : 0 ≤ y) (hC : 1 ≤ C)
    (hc : (16*u^2)^2 * (d:ℝ)^6 * 64 * 16^2 * C ≤ Weight d r)
    (hx : x ≤ (d:ℝ)^6 * (64*y))
    (hh : Weight d r^(h+1)*y ≤ 16^(n+2)*C^(h+1)*X) :
    Weight d r^h * ((16*u^2)^2*x) ≤ 16^n*C^h*X := by
  have hC' := zero_le_one.trans hC
  have hw := weight_nn d r
  let t := (16*u^2)^2 * (d:ℝ)^6 * 64
  calc
    _ ≤ Weight d r^h * ((16*u^2)^2 * ((d:ℝ)^6 * (64*y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (pow_nonneg hw _)
    _ = t * (Weight d r^h * y) := by unfold t; ring
    _ ≤ (Weight d r/(16^2*C)) * (Weight d r^h * y) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by linarith),← mul_assoc]
      exact hc
    _ = (Weight d r^(h+1)*y)/(16^2*C) := by rw [pow_succ]; ring
    _ ≤ (16^(n+2)*C^(h+1)*X)/(16^2*C) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by
      rw [pow_add (16:ℝ) n 2,pow_succ C h]
      have hc₀ := zero_lt_one.trans_le hC
      field_simp

theorem fork_pay (hM : ∀ u : ℝ, 1 ≤ u → ∀ i, M u (empty Z d) i = 0)
    (hQ : ∀ u : ℝ, 1 ≤ u → ∀ i, Q u (empty Z d) i = 0)
    (hm : Rate M) (hq : Rate Q)
    (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k) (hk : k+k = d)
    (hC : 1 ≤ C) (hr : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2) (hX : 0 ≤ X)
    (he : n+1+m = h) (hu : 1 ≤ u) (hd : u^2*h ≤ (d:ℝ))
    (ih : ∀ t : ℝ, 1 ≤ t → t^2*((h+1:ℕ):ℝ) ≤ d → h+1 ≤ k →
      Weight d r^(h+1)*four d (array r H (M t) (Q t) f (k-(h+1)) (n+2) m) ≤
      16^(n+2)*C^(h+1)*X) :
    Weight d r^h * ((16*u^2)^2*four d (array r H (M u) (Q u) f (k-h) (n+2) m)) ≤
      16^n*C^h*X := by
  have hp : 1 ≤ h := by omega
  by_cases hh : h+1 ≤ k
  · obtain ⟨t,ht,htu,htd,htp⟩ := shrink hp (by omega : h+1 ≤ d) hu hd
    apply pay (four_nn _ _) hC (charge hp hd hC hr) _ (ih t ht htd hh)
    rw [show k-h=k-(h+1)+1 by omega]
    apply (four_dark hz (hM u hu) (hQ u hu) hf hk (by omega) (by omega) r).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (four_moves (sq_nonneg _) (hm u t ht htu) (hq u t ht htu) _ _ _ _ _ _).trans
    rw [show n+2+m=h+1 by omega]
    exact mul_le_mul_of_nonneg_right htp (four_nn _ _)
  have hC' := zero_le_one.trans hC
  rw [four_over (hM u hu) (hQ u hu) hf (by omega),mul_zero,mul_zero]
  positivity

end LogRank.Square.Fast.Arc.Swap
