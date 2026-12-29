module

public import LogRank.SwapSignalPolar

/-! A fixed positive response matrix and a low trace norm tensor, tested on actual Boolean columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapSignal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm BlockMoment SwapBasis SwapDual
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}
variable {w : X → I → ℝ}
variable {f : X → Y → Bool} {q₀ : I → ℝ} {z : J → ℝ}

omit [Fintype X] in
theorem read_product (b u : I → ℝ) (v p : J → ℝ) :
    b ⬝ᵥ (vecMulVec u v *ᵥ p) = (b ⬝ᵥ u) * (v ⬝ᵥ p) := by
  simp only [dotProduct,mulVec,vecMulVec_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A single weighted response equation works for every representation of a
genuine column in both spaces. No averaging of the column is required. -/
theorem column (w : X → I → ℝ) (x : X) (y : Y)
    (ha : ∀ i, q₀ ⬝ᵥ a i = Paths.signed f i y)
    (hg : ∀ i, z ⬝ᵥ g i = Paths.signed f i y) (v : I → ℝ) :
    q₀ ⬝ᵥ (SwapDual.test a g x w *ᵥ tensor v z) =
      -Paths.signed f x y * (q₀ ⬝ᵥ (gain a x w *ᵥ v)) := by
  change q₀ ⬝ᵥ ((∑ i, vecMulVec (a i) (tensor (w i) (g i-g x))) *ᵥ tensor v z) = _
  rw [gain,Matrix.sum_mulVec,Matrix.sum_mulVec,dotProduct_sum,dotProduct_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [read_product,read_product,mul_dot,dotProduct_comm (g i-g x),
      dotProduct_sub,dotProduct_sub,ha,ha,hg,hg]
  have he := _root_.LogRank.Angle.sign_square f x y
  have hi := _root_.LogRank.Angle.sign_square f i y
  linear_combination (w i ⬝ᵥ v)*hi - (w i ⬝ᵥ v)*he

structure Certificate (a : X → I → ℝ) (g : X → J → ℝ) (x : X)
    (k : ℕ) (v : X → I → ℝ) : Prop where
  positive : (gain a x v).PosSemidef
  gap : √k * nuclear (SwapDual.test a g x v) < (gain a x v).trace

variable [Fintype Y] {B : Y → I → ℝ}

theorem outside (hf : Critical f r h k) (ha : Labels f a B h)
    (hg : ∀ i, g i ⬝ᵥ g i = 1) (hj : Fintype.card J ≤ 2^h) :
    ∃ U : Finset X, 2^h * U.card < Fintype.card X ∧
      ∀ x ∉ U, ∃ v, Certificate a g x k v := by
  obtain ⟨U,hU,hv⟩ := hf.signed ha hg hj
  refine ⟨U,hU,fun x hx => ?_⟩
  obtain ⟨v,_,hh⟩ := hv x hx
  obtain ⟨w,hp,hw⟩ := orient (Real.sqrt_nonneg _) hh
  exact ⟨w,hp,hw⟩

end LogRank.SwapSignal
