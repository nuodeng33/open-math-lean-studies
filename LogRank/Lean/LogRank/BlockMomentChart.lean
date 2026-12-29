module

public import LogRank.BlockMomentSlice

/-! The Boolean identity produces a quadratic formula for every true row difference. -/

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

structure Chart (f : X → Y → Bool) (a : X → I → ℝ) (B : Y → I → ℝ) (h : ℕ) : Prop where
  card : Fintype.card I ≤ 2^h
  sign : ∀ i y, B y ⬝ᵥ a i = Paths.signed f i y
  iso : ∀ v w, mean (fun y => (v ⬝ᵥ B y)*(w ⬝ᵥ B y)) = v ⬝ᵥ w

theorem Chart.toLabels [Nonempty Y] (H : Chart f a B h) : Labels f a B h := by
  refine ⟨H.card,?_,H.sign,?_⟩
  · intro i
    rw [← H.iso]
    simp_rw [dotProduct_comm (a i),H.sign i,← sq,_root_.LogRank.Angle.sign_square]
    exact PairLaw.const _
  intro v
  rw [PairLaw.sum_eq]
  simp only [sq,H.iso,le_refl]

theorem Chart.difference (H : Chart f a B h) (x i : X) (y : Y) :
    Paths.signed f x y * ((a i-a x) ⬝ᵥ B y)^2 = -2*((a i-a x) ⬝ᵥ B y) := by
  rw [sub_dotProduct,dotProduct_comm (a i),dotProduct_comm (a x),H.sign,H.sign]
  have hz := Angle.sign_square f x y
  have hw := Angle.sign_square f i y
  linear_combination (Paths.signed f x y) * hw +
    (Paths.signed f x y-2*Paths.signed f i y) * hz

theorem Chart.split (H : Chart f a B h) (x i : X) (v : I → ℝ) :
    (a i-a x) ⬝ᵥ (slice f B x v *ᵥ (a i-a x)) = -2*(v ⬝ᵥ (a i-a x)) := by
  rw [scalar,← H.iso v (a i-a x),← times]
  apply PairLaw.eq_of
  intro y
  linear_combination (v ⬝ᵥ B y) * H.difference x i y

end LogRank.BlockMoment
