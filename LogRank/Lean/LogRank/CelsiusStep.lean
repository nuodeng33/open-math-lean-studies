module

public import LogRank.Celsius

/-! Heat transfer between two arbitrary parameter values on one diagonal ray. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

variable {s t : ℝ}

def heat (t : ℝ) (g : I → ℝ) (F : FieldOf I) :=
  tintField (fun i => exp (t*g i)) F

omit [Fintype I] in
theorem heat_add (s t : ℝ) (g : I → ℝ) (F : FieldOf I) :
    heat s g (heat t g F) = heat (s+t) g F := by
  rw [heat,heat,heat,tint_tint]
  have he (i) : exp (t*g i) * exp (s*g i) = exp ((s+t)*g i) := by
    rw [← Real.exp_add,add_mul,add_comm]
  exact congrArg (fun a => tintField a F) (funext he)

omit [Fintype I] in
theorem heat_sub (s t : ℝ) (g : I → ℝ) (F : FieldOf I) :
    heat (t-s) g (heat s g F) = heat t g F := by
  rw [heat_add,sub_add_cancel]

theorem within_heat (t : ℝ) (g : I → ℝ) (hf : Within k F) : Within k (heat t g F) :=
  within_tint _ hf

theorem heat_mono (hf : Within k F) (hk : k ≤ d) (hg : ∀ i, 0 ≤ g i) (hst : s ≤ t) :
    sqMean d (heat s g F) ≤ sqMean d (heat t g F) := by
  rw [← heat_sub s t g F]
  exact tint_gain (within_heat s g hf) hk
    (fun i => Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hst) (hg i)))

theorem heat_load_between (hf : Within k F) (hk : k ≤ d) (g : I → ℝ) (s t : ℝ) :
    (2*exp 1*(t-s)) * load d g (heat s g F) ≤ sqMean d (heat t g F) := by
  rw [← heat_sub s t g F]
  exact heat_load (within_heat s g hf) hk (t-s) g

theorem heat_grad_between (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (hg : ∀ i, 0 ≤ g i) (hst : s < t) :
    (∑ j, ∑ l, ∑ i, ∑ r, g i * g r *
      sqMean d (part i (heat s g (F j)) * part r (heat s g (F l)))) ≤
        ((t-s)^2)⁻¹ * ∑ j, ∑ l,
          sqMean d (heat t g (F j) * heat t g (F l)) := by
  have h := heat_grad (fun j => heat s g (F j)) (fun j => within_heat s g (hf j))
    hk hg (sub_pos.mpr hst)
  have he (j) : tintField (fun i => exp ((t-s)*g i)) (heat s g (F j)) =
      heat t g (F j) := heat_sub s t g (F j)
  simpa only [he] using h

theorem heat_product_mono (hf : Within k F) (hw : Within m G) (hk : k+m ≤ d)
    (hg : ∀ i, 0 ≤ g i) (hst : s ≤ t) :
    sqMean d (heat s g F * heat s g G) ≤ sqMean d (heat t g F * heat t g G) :=
  heat_mono (hf.mul hw) hk hg hst

end LogRank.Celsius
