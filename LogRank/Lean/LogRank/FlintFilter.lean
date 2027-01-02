module

public import LogRank.FlintSplit

/-! The added measurement space is arbitrary and may be chosen after fitting. Its trace enters just once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I : Type} [Fintype Z] [Fintype I] {d h K s : ℕ}
    {u g : Key Z h → ℝ} {F P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {R ρ ε δ α μ η : ℝ}

def price (K d h s : ℕ) (ρ ε δ R μ η : ℝ) :=
  Fold.screenCost K d h s ρ ε δ (4^h * (R/2))
    (((4:ℝ)^h)^2 * ((R^2)^2 * prior h)) ((R/2)^2 * μ)
    ((R/2)^2 * (prior h + μ)) ((ε^2 * ((4:ℝ)^h)^2 + η^2) * (R/2)^2)

theorem observe (hf : Joint (kernel u) V R F) (ht : Jade.Target P ε u)
    (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hz : ∀ i, V (Jet.empty Z h) i = 0) (hm : Angle.mass V ≤ μ)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    α^(2*s) * en (read (down Z h * F) (concat g g) s) ≤
      price K d h s ρ ε δ R μ η := by
  have h₀ := prior_le ht.small
  have hb : Cost (up Z h * pull (kernel u) R F) ((4^h * (R/2))^2) := by
    rw [mul_pow]
    exact up_cost.comp hf.first (sq_nonneg _)
  have hB := (up_cost.frobenius (pull (kernel u) R F)).trans
    (mul_le_mul_of_nonneg_left ((hf.pull_mass _).trans
      (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))) (sq_nonneg _))
  have hN := (adv_mass_left (down_short (Z := Z) (d := h)) F).trans
    (hf.mass.trans (mul_le_mul_of_nonneg_left (add_le_add h₀ hm) (sq_nonneg _)))
  exact ho _ (projected_short down_short hf.short) (hf.empty hz)
    _ _ _ _ _ _ hb hB (hf.offset hm) hN (by positivity) (hf.legal ht hv)

def EveryFilter (K d : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) (P : Op Z h) : Prop :=
  ∀ (I : Type) [Fintype I] (V : Matrix (Key Z h) I ℝ) (R μ η : ℝ),
    0 < R → (∀ i, V (Jet.empty Z h) i = 0) → Angle.mass V ≤ μ →
    Cost (down Z h * V - P * (down Z h * V)) (η^2) →
    ∃ F : Op Z h, Joint (kernel u) V R F ∧ ∀ s, 1 ≤ s → s ≤ h →
      α^(2*s) * en (read (down Z h * F) (concat g g) s) ≤
        price K d h s ρ ε δ R μ η

theorem every (ht : Jade.Target P ε u) (hs : ∀ s, 1 ≤ s → s ≤ h →
    Fold.Screen K d s ρ ε δ α g u P) : EveryFilter K d ρ ε δ α g u P := by
  intro J _ A x y z hx hz hm ha
  obtain ⟨G,hG⟩ := exists_joint (kernel u) A hx
  exact ⟨G,hG,fun _ hi hj => observe hG ht (hs _ hi hj) hz hm ha⟩

end LogRank.Flint
