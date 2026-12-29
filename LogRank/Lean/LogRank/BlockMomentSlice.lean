module

public import LogRank.BlockCommProtocol
public import LogRank.PairLawAverage

/-! The signed third moment can be contracted in any of its three indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}

def slice (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (v : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun j k => mean fun y => Paths.signed f x y * (v ⬝ᵥ B y) * B y j * B y k

theorem symm (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (v : I → ℝ) :
    (slice f B x v)ᵀ = slice f B x v := by
  ext j k
  exact PairLaw.eq_of fun y => mul_right_comm _ _ _

theorem row_dot (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (v w : I → ℝ) (j : I) :
    (slice f B x v *ᵥ w) j =
      mean fun y => Paths.signed f x y * (v ⬝ᵥ B y) * B y j * (w ⬝ᵥ B y) := by
  simp only [slice,Matrix.mulVec,dotProduct,Matrix.of_apply,← times',← sum_out,mul_sum]
  apply PairLaw.eq_of
  intro y
  exact sum_congr rfl fun _ _ => by ring

theorem interchange (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (v w : I → ℝ) :
    slice f B x v *ᵥ w = slice f B x w *ᵥ v := by
  funext j
  rw [row_dot,row_dot]
  apply PairLaw.eq_of
  intro y
  ring

theorem scalar (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (v w u : I → ℝ) :
    u ⬝ᵥ (slice f B x v *ᵥ w) =
      mean fun y => Paths.signed f x y * (v ⬝ᵥ B y) * (u ⬝ᵥ B y) * (w ⬝ᵥ B y) := by
  rw [dotProduct]
  simp_rw [row_dot,← times]
  rw [← sum_out]
  apply PairLaw.eq_of
  intro y
  rw [show u ⬝ᵥ B y = ∑ j, u j * B y j from rfl,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end LogRank.BlockMoment
