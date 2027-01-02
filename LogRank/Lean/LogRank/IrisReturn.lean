module

public import LogRank.IrisPhysical
public import LogRank.IrisUnwind

/-! The first axis alone recovers an entire prefix in the original alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}
variable {N j : ℕ} {u : Coef Z d}

theorem first_axis (g : Coef Z d) (U V : Op Z d) (w : Axis Z d → ℝ) :
    en (tensorRead (pair₁ g) (tint (w ∘ Sum.inl) (letterWord U)) 1) ≤
      en (tensorRead (pair₁ g) (tint w (letters U V)) 1) := by
  rw [tensorRead_tint_letterWord,raw_read,read_first,read_first,en_sum,en_sum,
    Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact le_of_eq (sum_congr rfl fun i _ => by
    simp [mulVec,dotProduct,mul_diagonal])

theorem prefix_field (hd : 1 ≤ d) (hc : central u) (hj : j ≤ N)
    (hU : U = Q u) (hV : Vᵀ * V = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (he : ∀ i, w (Sum.inl i) = W (bandTime (N+1)) (band u N i) (bandTime j))
    (g : Coef Z d) :
    en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ g) ≤
      4 * ((2:ℝ)^(12*d) * sqMean d (field g r U V w v)) := by
  subst U
  have he' : w ∘ Sum.inl = fun i => W (bandTime (N+1)) (band u N i) (bandTime j) :=
    funext he
  have h₀ := first_axis g (Q u) V w
  rw [he'] at h₀
  apply (band_prefix_read g hc hj).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply h₀.trans
  apply (le_mul_of_one_le_left (en_nn _) (one_le_pow₀ (n := 2*1) ha)).trans
  apply unchart_read (letters_deep (Q u) V) (positive₁_pow Z d)
    (product_cost (Q_right u) hV) hw hv ha (sqMean_nn _) (pair₁ g) _ 1 le_rfl hd
  exact fun n _ hn => showAt_tensor_lower hr.ge (pair₁ g) _ n hn

end LogRank.Iris
