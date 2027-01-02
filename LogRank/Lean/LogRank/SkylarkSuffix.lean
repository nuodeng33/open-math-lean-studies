module

public import LogRank.SkylarkTags
public import LogRank.ArcBandOrthogonal

/-! The empty suffix handles the only part that can reach top degree. All other columns use single-letter suffixes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Amber (old tag)

theorem outer_cost {w : I → ℝ} (ha : en a ≤ 1) (hw : en w ≤ b^2) :
    Cost (vecMulVec w a) (b^2) := by
  intro x
  have hv : vecMulVec w a *ᵥ x = (a ⬝ᵥ x) • w := by
    funext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hs : (a ⬝ᵥ x)^2 ≤ en a * en x := Angle.cs _ _
  rw [hv,en_factor,mul_comm]
  exact mul_le_mul hw (hs.trans (mul_le_of_le_one_left (en_nn x) ha)) (sq_nonneg _) (sq_nonneg _)

abbrev Aux (Z : Type) (d : ℕ) := Z ⊕ Key Z d

def suffix (hd : 1 ≤ d) (a : Coef Z d) (b : ℝ) :=
  vecMulVec (Jet.one (Aux Z d) d) a + b • signs Z (Key Z d) hd

theorem suffix_cost (hd : 1 ≤ d) (hb : 1 ≤ b) (ha : en a ≤ 1) :
    Cost (suffix hd a b) ((2*b)^2) := by
  have hp := zero_le_one.trans hb
  rw [two_mul]
  refine Arc.cost_add_sq hp hp (outer_cost ha ((one_en _ _).trans_le (one_le_pow₀ hb))) ?_
  intro x
  rw [smul_mulVec,en_factor]
  exact mul_le_mul_of_nonneg_left (signs_short hd x) (sq_nonneg _)

theorem suffix_apply {q : Coef (Aux Z d) d} (hd : 1 ≤ d)
    (hz : q (empty (Aux Z d) d) = 0)
    (ht : kernel q * signs Z (Key Z d) hd = inject d (old Z (Key Z d)) * B) :
    kernel q * suffix hd a b = vecMulVec (up _ d *ᵥ q) a +
      b • (inject d (old Z (Key Z d)) * B) := by
  rw [suffix,Matrix.mul_add,mul_vecMulVec,empty_column hz,Matrix.mul_smul,ht]

end LogRank.Skylark
