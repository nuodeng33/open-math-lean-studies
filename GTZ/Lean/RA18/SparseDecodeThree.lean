module

public import RA18.SparseDecode
public import RA18.CubicCounts
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At rank three the convex decoding test needs six rows and at most six chosen triples. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


theorem weighted_three :
    ¬ Weighted 3 ↔
    ∃ (V : Frame 6 3) (T : Finset (Finset (Fin 6))), Bad V T := by
  constructor
  · intro hf
    obtain ⟨k,n,B,d,he⟩ := minimum_exists (fun h =>
      hf (weighted_of_original h (by decide : 1 ≤ 3)))
    have hk : k = 3 := by
      have h := he.rank
      by_contra hn
      exact hf (he.smaller 3 (by decide) (by omega))
    subst k
    have hn := he.six
    subst n
    exact extremal_bad he
  rintro ⟨_,_,h⟩
  exact bad_fails (by decide) h

theorem original_three :
    (∃ n : ℕ, 3 < n ∧ ¬ Claim n 3) ↔
    ∃ (V : Frame 6 3) (T : Finset (Finset (Fin 6))), Bad V T :=
  Cubic.original_rank_three.trans (Cubic.failure_iff_rat.symm.trans weighted_three)

end RA18.Weight.Decoder
