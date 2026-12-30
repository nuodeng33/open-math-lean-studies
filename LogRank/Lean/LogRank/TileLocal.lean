module

public import LogRank.TileIntegral

/-! A uniform count in every ball of integer functions in a prepared real column space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [Fintype X] [Nonempty X] {τ p : ℝ}
  {z : EuclideanSpace ℝ X} {v : Y → EuclideanSpace ℝ X}
  {V : Submodule ℝ (EuclideanSpace ℝ X)}

/-- A local packing bound after a single preparation. The functions and
the real center can both be chosen after the retained rows are fixed. -/
theorem sturdy_points (ht : 0 < τ) (hu : τ ≤ 1) (hv : Mail.Sturdy V τ)
    {S : Finset Y} (hV : ∀ i, v i ∈ V) (hi : ∀ i, integral (v i))
    (hf : Function.Injective v) (hp : 0 < p)
    (hn : ∀ i, ‖v i-z‖^2 ≤ p * Fintype.card X)
    (hd : τ * Module.finrank ℝ V ≤ 2^m * 2^91 * p) :
    log S.card ≤ 2^93 * (m+1:ℝ) * p / τ := by
  have hN : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  let l := Real.sqrt (τ*Fintype.card X/(2:ℝ)^54)
  let R := 2^54*p/τ
  have hl : 0 < l := by unfold l; positivity
  have hw : width V l := width_of_sturdy_strong capture ht hu hv
  have he : l^2*R = p*Fintype.card X := by
    unfold l R
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hb : (Module.finrank ℝ V:ℝ) ≤ 2^m * 2^37 * R := by
    unfold R
    rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [hd]
  refine (width_points (S:=S) hl hw hV hi hf (by unfold R; positivity : 0 < R)
    (z:=z) (fun i => (hn i).trans_eq he.symm) hb).trans_eq ?_
  unfold R
  ring

end LogRank.Tile
