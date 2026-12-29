module

public import LogRank.BlockFourthCut

/-! Factor the actual quadratic residual through pairs of exceptional indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}
variable [Fintype J] {E : J → Matrix I I ℝ} {H : Matrix I I ℝ}

omit [Fintype Y] in
theorem rewrite_form (U : Matrix I J ℝ) (A : Matrix I I ℝ) (v : J → ℝ) :
    (U *ᵥ v) ⬝ᵥ (A *ᵥ U *ᵥ v) =
      ∑ p : J × J, v p.1 * v p.2 * (Uᵀ * A * U) p.1 p.2 := by
  have h : (U *ᵥ v) ⬝ᵥ (A *ᵥ U *ᵥ v) = v ⬝ᵥ ((Uᵀ*A*U) *ᵥ v) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v Uᵀ,← mulVec_transpose,transpose_transpose]
  rw [h,Fintype.sum_prod_type]
  simp only [dotProduct,Matrix.mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem residual_rank [Fintype X] (U : Matrix I J ℝ) (V : Matrix J I ℝ) :
    (residual f a B x (U*V)).rank ≤ (Fintype.card J)^2 := by
  let u (i : X) := V *ᵥ (a i-a x)
  let P : Matrix X (J × J) ℝ := Matrix.of fun i p => u i p.1 * u i p.2
  let Q : Matrix (J × J) I ℝ := Matrix.of fun p j =>
    (Uᵀ * BlockMoment.slice f B x (Pi.single j 1) * U) p.1 p.2
  have he : residual f a B x (U*V) = P * Q := by
    ext i j
    have h := residual_dot (f := f) (a := a) (B := B) (x := x) (H := U*V) (Pi.single j 1) i
    rw [dotProduct_single,mul_one,← mulVec_mulVec,rewrite_form] at h
    exact h
  rw [he]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq ?_)
  rw [Fintype.card_prod,sq]

end LogRank.BlockFourth
