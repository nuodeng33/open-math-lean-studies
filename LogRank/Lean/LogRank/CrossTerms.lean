module

public import LogRank.SampleExponential

/-! The rectangular operators and top-pair data used in the crossed comparison. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


def tens (v : H → ℝ) (w : L → ℝ) (p : H × L) := v p.1 * w p.2

def flat (M : Matrix H I ℝ) (p : H × I) := M p.1 p.2

def opLE (M : Matrix H L ℝ) (t : ℝ) : Prop :=
  ∀ w : L → ℝ, test M w ≤ t^2 * (w ⬝ᵥ w)

def probe (Q : Matrix Z (H × L) ℝ) (M : Matrix H I ℝ) (w : L → ℝ) :=
  ∑ j, test Q (tens (M.col j) w)

open scoped Classical in
def small (U : Finset Y) (A : Y → Matrix H I ℝ) (S : Matrix L I ℝ) (t : ℝ) :=
  U.filter fun y => opLE (A y * Sᵀ) t

structure CrossWitness (Q : Matrix Z (H × L) ℝ) (K t : ℝ) (V : Finset Y) where
  v : V → H → ℝ
  w : V → L → ℝ
  B : V → Matrix H L ℝ
  c : V → Z → ℝ
  left : ∀ i, v i ⬝ᵥ v i = 1
  right : ∀ i, w i ⬝ᵥ w i = 1
  apply_left : ∀ i, B i *ᵥ w i = v i
  apply_right : ∀ i, (B i)ᵀ *ᵥ v i = w i
  short : ∀ i, Contractive (B i)
  short_trans : ∀ i, Contractive (B i)ᵀ
  budget : ∀ i, c i ⬝ᵥ c i ≤ (t⁻¹)^2
  lift : ∀ i, flat (B i) = Qᵀ *ᵥ c i
  tail : ∀ s : ℝ,
    (∑ i, ∑ j, if 2*(s+2)/(K*t^2) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * exp (-s) * (V.card:ℝ)^2

end LogRank.Moment
