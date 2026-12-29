module

public import LogRank.PhaseGramFactors

/-! Four elementary product vectors for one real coordinate of a complex phase. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix

def realStep (s x : ℝ) : ℂ := 1 + ↑(s*x)
def imagStep (s x : ℝ) : ℂ := 1 + ↑(s*x) * Complex.I

def direction (a b p q : ℝ) : ℂ :=
  ↑(a*p + b*q) + ↑(a*b - p*q) * Complex.I

theorem four_products (s a b p q : ℝ) :
    (4 : ℂ)⁻¹ *
      ((imagStep s a * realStep s b) * star (imagStep s p * realStep s q) +
       (imagStep (-s) a * realStep (-s) b) * star (imagStep (-s) p * realStep (-s) q) +
       (realStep s a * imagStep s b) * star (realStep s p * imagStep s q) +
       (realStep (-s) a * imagStep (-s) b) * star (realStep (-s) p * imagStep (-s) q)) =
    1 + ((↑(s^2) : ℂ) * direction a b p q + (↑(s^2) : ℂ)^2 * ↑(a*p*b*q)) := by
  simp [imagStep, realStep, direction]
  ring_nf
  rw [Complex.I_sq]
  ring

variable {X Y : Type}

def stepMatrix (s : ℝ) (a : X → ℝ) (b : Y → ℝ) : CellMatrix X Y :=
  Matrix.of fun i j =>
    1 + ((↑(s^2) : ℂ) * direction (a i.1) (b i.2) (a j.1) (b j.2) +
      (↑(s^2) : ℂ)^2 * ↑(a i.1*a j.1*b i.2*b j.2))

theorem stepMatrix_sep (s : ℝ) (a : X → ℝ) (b : Y → ℝ) :
    Separable (stepMatrix s a b) := by
  have h₁ := atom_sep (imagStep s ∘ a) (realStep s ∘ b)
  have h₂ := atom_sep (imagStep (-s) ∘ a) (realStep (-s) ∘ b)
  have h₃ := atom_sep (realStep s ∘ a) (imagStep s ∘ b)
  have h₄ := atom_sep (realStep (-s) ∘ a) (imagStep (-s) ∘ b)
  have h := (((h₁.add h₂).add h₃).add h₄).smul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
  convert h using 1
  ext i j
  simp only [stepMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, atom,
    Function.comp_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  exact (four_products s _ _ _ _).symm

end LogRank.PhaseGram
