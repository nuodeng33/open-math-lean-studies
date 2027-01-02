module

public import LogRank.JadeInput

/-! Invert the measurements at each band time before pairing with a last coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem Input.window (a : Input m k L η ξ f P) (b : Target P η u)
    (hn : 1 ≤ (16:ℝ)^(N+1)*η) (hj : j ≤ N+1) (hs : 1 ≤ s) (hs' : s ≤ d) :
    L^(2*s) * en (read (letter (Q u) * bandDial u N (bandTime j)) f s) ≤
      16^j * Jade.scale d ξ := by
  have he := a.order
  subst d
  have hd := a.length_pos
  have hl := a.one
  have hx := a.fee
  have ht := bandTime_mono hj
  have h := Rill.window_transfer a.power (N := N) a.pos b.symm a.short a.scale a.room a.length
    (by positivity : 0 < 2^(31*(k+k))*ξ)
    (fun t h => Rill.weighted_show a.power hd hl h.1 h.2 hn b.small b.symm a.zero
      a.price a.shrink b.close a.empty_row a.damped a.obs a.fee a.pay)
    (bandTime j) ⟨bandTime_nonneg _,ht⟩
  let Y := 4 * ((2:ℝ)^(31*(k+k))*ξ)
  have hy : 0 < Y := by unfold Y; positivity
  have hr : ((k+k:ℕ):ℝ)*L^2 ≤ (√((k+k:ℕ):ℝ)*L)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [bandDial,← tensorRead_tint_letterWord,Jade.scale,mul_left_comm ((16:ℝ)^j)]
  refine unchart_read (V := fun i => V (band u N i) (bandTime j)) (letterWord_deep (Q u)) (positive₁_pow Z (k+k))
    (changeProduct_cost (Q_right u))
    (fun _ => ⟨(W_pos _ _ _).le,W_le_one _ ht⟩)
    (fun _ => ⟨V_lower _ _,V_le_one _ _⟩) hl (by positivity) (pair₁ f) ?_ s hs hs'
  intro n _ hn'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow ((16:ℝ)^j),Real.sq_sqrt hy.le]
  apply le_trans (le_mul_of_one_le_left (sq_nonneg _) (Rill.q_band (Rill.gap a.power).1.le j))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left
    (showAt_tensor_square hr _ _ n hn') (Rill.q_pos _ _).le).trans h

end LogRank.Jade
