module

public import LogRank.ArcRange
public import LogRank.ArcCouple

/-! Control the simultaneous first and second marks from the energy at a single later level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}


theorem ready (hjm : j ≤ m) (hf : DegreeLE f k) (hk : k+k=d)
    (hr : 0 < r) (hbig : Large d r) (v : Coef Z d) (N : ℕ)
    (hp : 1 ≤ h) (hh : h ≤ k) :
    Ready v f r k h N j m := by
  have hd : h ≤ d := by omega
  unfold Ready
  rw [show (2:ℝ)^40 = 16*2^36 by norm_num]
  apply couple_bound (G_symm v N j) (G_sq v N j) (G_symm v N m) (G_sq v N m)
    (G_nested' v N hjm) (read_bent_zero _ _) hf hk (by norm_num)
    (hbig.take (by norm_num)) _ hp hh
    (one_le_inv₀ (gap_pos hp hd) |>.mpr (gap_small hd)) (gap_reverse hp hd)
  intro a ha ha' t ht ht'
  exact drift hjm hf hk hr hbig v N ha ha' ht ht'

def Cap (v f : Coef Z d) (r : ℝ) (k N : ℕ) (ρ X : ℝ) :=
  ∀ j ≤ N+1, energy r (viewAt v N j) f k d ≤ ρ^j * X

end LogRank.Square.Fast.Arc
