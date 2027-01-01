module

public import LogRank.RiverCost

/-! An operator bound with a relative main term on each list and no restriction on ambient dimensions. -/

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


def price (c η ε : ℝ) (m : ℕ) := (η^2)^m * c^2 + 4*ε

theorem transfer {z : X → J → ℝ} {w : Y → W → ℝ}
    (h : Tied f L U T x y) (hl : 2 ≤ L)
    (hz : Grove.SeparatedTail U z η ((U.card:ℝ)*ε))
    (hw : Grove.SeparatedTail T w a ((T.card:ℝ)*b))
    {D : Matrix (Canopy.Deck W H n) (Canopy.Deck J H m) ℝ} (hD : Contractive D) :
    let c := (Equinox.norm f U T)⁻¹
    (mixed U T (fun i => D *ᵥ lifted x z m i) (lifted y w n))^2 ≤
        price c η ε m * price c a b n := by
  intro c
  have h₁ : weight U (lifted x z m) ≤ price c η ε m := cost h.toAligned h.peak hl hz m
  have h₂ := cost h.toAligned.swap h.peak.swap hl hw n
  rw [swap_norm f U T] at h₂
  exact (cs _ _ _ _).trans (mul_le_mul ((weight_contract hD U (lifted x z m)).trans h₁)
    h₂ (weight_nn _ _) ((weight_nn _ _).trans h₁))

theorem joint {z : X → J → ℝ} {w : Y → W → ℝ}
    (h : Tied f L U T x y) (hl : 2 ≤ L)
    (hz : Grove.SeparatedTail U z η ((U.card:ℝ)*ε))
    (hw : Grove.SeparatedTail T w η ((T.card:ℝ)*ε))
    {D : Matrix (Canopy.Deck W H m) (Canopy.Deck J H m) ℝ} (hD : Contractive D) :
    mixed U T (fun i => D *ᵥ lifted x z m i) (lifted y w m) ≤
        price (Equinox.norm f U T)⁻¹ η ε m := by
  have hp := transfer h hl hz hw hD
  have h₁ := cost h.toAligned h.peak hl hz m
  exact le_of_sq_le_sq (hp.trans_eq (sq _).symm) ((weight_nn _ _).trans h₁)

end LogRank.River
