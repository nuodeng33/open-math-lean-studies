import LetterAxis

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

def fit (n d k : ℕ) (δ r h : ℝ) :=
  (h / powers (r*δ) k) • agg n d k δ r

def signal (n : ℕ) (h : ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some _ => h

theorem fit_degree (n d k : ℕ) (δ r h : ℝ) :
    DegreeLE (fit n d k δ r h) k := by
  intro w hw
  simp only [fit, Pi.smul_apply, agg_degree n d k δ r w hw, smul_zero]

theorem fit_zero (n d k : ℕ) (δ r h : ℝ) :
    fit n d k δ r h (Jet.empty _ _) = 0 := by
  rw [fit, Pi.smul_apply, agg_empty, smul_zero]

theorem fit_min (n d k : ℕ) (δ L h : ℝ) :
    NilTest.Minimal k (points n δ) L (fit n d k δ L⁻¹ h) := by
  apply in_span_minimal _ _ _ (fit_degree _ _ _ _ _ _)
  exact Submodule.smul_mem _ _ (agg_span _ _ _ _ _)

theorem fit_en (n : ℕ) (hd : k ≤ d) (hk : 0 < k)
    (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) (h : ℝ) :
    en (fit n d k δ r h) = (n:ℝ) * h^2 / powers (r*δ) k := by
  rw [fit,Square.en_factor,agg_en n δ r hd]
  have hpos := powers_pos (mul_pos hr hδ) hk
  field_simp

theorem agg_eval (i : Fin n) (δ r : ℝ) (hk : k ≤ d) :
    Jet.eval (r • points n δ (some i)) ⬝ᵥ agg n d k δ r = powers (r*δ) k := by
  have he := agg_at i δ r hk
  rwa [row,sub_dotProduct,trimEval_dot _ (agg_degree _ _ _ _ _),one_dot,
    agg_empty,sub_zero] at he

theorem fit_eval (hd : k ≤ d) (hk : 0 < k)
    (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) (h : ℝ) (i : Option (Fin n)) :
    Jet.eval (r • points n δ i) ⬝ᵥ fit n d k δ r h = signal n h i := by
  cases i with
  | none => rw [points,smul_zero,eval_zero,one_dot,fit_zero];rfl
  | some i =>
    rw [fit, dotProduct_smul, smul_eq_mul, agg_eval i _ _ hd,
       div_mul_cancel₀ h (powers_pos (mul_pos hr hδ) hk).ne']
    rfl

theorem least (hd : k ≤ d) (hk : 0 < k)
    (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) (h : ℝ)
    (g : Key (Fin n) d → ℝ) (hg : DegreeLE g k)
    (he : ∀ i, Jet.eval (r • points n δ i) ⬝ᵥ g = signal n h i) :
    (n:ℝ)*h^2 / powers (r*δ) k ≤ en g := by
  have hmin : NilTest.Minimal k (points n δ) r⁻¹ (fit n d k δ r h) := by
    simpa only [inv_inv] using fit_min n d k δ r⁻¹ h
  have hp := hmin.2 g hg (by
    intro i
    rw [inv_inv,he,fit_eval hd hk hδ hr])
  rw [← hp,fit_en n hd hk hδ hr]
  exact le_add_of_nonneg_right (en_nn _)

end LetterCost
end
