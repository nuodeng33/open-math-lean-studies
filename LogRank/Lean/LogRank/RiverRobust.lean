module

public import LogRank.RiverError

/-! Lower bound for the coefficient needed to recover signs on the whole selection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


variable {d : ℕ}

def Robust (f : X → Y → Bool) (U : Finset X) (T : Finset Y) (x : X → H → ℝ)
    (y : Y → H → ℝ) (d m : ℕ) : Prop :=
  ∀ (D : Matrix (Canopy.Deck H H m) (Canopy.Deck H H m) ℝ), Contractive D →
    ∀ a b : ℝ, 0 < a → a ≤ 1 → 2*b^2 ≤ a^2*(d:ℝ)^(2*m) →
      (1-a)^2 ≤ cells U T (fun i j =>
        (Paths.signed f i j - b * Equinox.norm f U T * read D x y i j)^2)

theorem robust [Fintype Y] (hf : (LogRankConjecture.commMatrix f).rank ≤ r)
    (h : Tied f L U T x y) (hd : 1 ≤ d) (hl : 2 ≤ L) (hp : needed r d m ≤ L)
    (hv : (d:ℝ) ≤ Equinox.norm f U T) : Robust f U T x y d m := by
  intro D hD t u ht ht' hu
  refine square_error h.row h.col ht ht' (fun i j =>
    u * Equinox.norm f U T * read D x y i j) ?_ f
  have hh := relative hf h hd hl hp hv hD
  have hv' := norm_pos f h.row h.col
  have hd' : (0:ℝ) < d := by positivity
  simp only [cells,mul_pow,avg_mul]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u^2 * Equinox.norm f U T ^ 2)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans _ hu
  apply le_of_eq
  field_simp

end LogRank.River
