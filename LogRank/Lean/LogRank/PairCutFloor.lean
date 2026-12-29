module

public import LogRank.PairCutEnergy

/-! One quarter of the edge energy survives subtraction of any scalar in the lower half of the unit interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairCut

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment PairBlock
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}
variable [Fintype I] {v : Matrix X I ℝ} {P : Y → Matrix I I ℝ}

theorem portion (hp : 0 ≤ p) (hd : 0 ≤ δ) (hμ : 0 ≤ μ) (hl : μ ≤ 1)
    (ht : 256*δ ≤ μ^2) : 3*δ^2 ≤ μ ∧
    p*μ^2/16 ≤ p/2*(μ-3*δ^2)*(μ-4*δ)-10*δ*p := by
  have hv : μ^2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right hμ hl
  have hr : δ ≤ 1 := by linarith
  have h₁ : μ/2 ≤ μ-3*δ^2 := by
    linarith only [ht,hv,hμ,mul_le_of_le_one_right hd hr]
  have h₂ : μ/2 ≤ μ-4*δ := by linarith only [ht,hv,hμ]
  have hm := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ μ/2).trans h₁)
  exact ⟨by linarith,by linarith only [mul_le_mul_of_nonneg_left hm hp,
    mul_le_mul_of_nonneg_left ht hp,mul_nonneg hp hd]⟩

omit [Fintype X] [Fintype Y] in
theorem cell (f : X → Y → Bool) (w : Bool) (i : X) (y : Y)
    (ht : t ≤ 1/2) : hit f w i y ≤ 4*(hit f w i y - t)^2 := by
  unfold hit
  split
  · positivity
  nlinarith only [sq_nonneg (1/2-t),ht]

theorem lower [Nonempty X] [Nonempty Y] (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hv : Band v b μ (δ^2) n)
    (hq : Cuts f w p δ u Q) (hp : Cuts (Function.swap f) w p δ v P)
    (ht : t ≤ 1/2) (hμ : 0 ≤ μ) (hl : μ ≤ 1) (he : 256*δ ≤ μ^2) :
    p*μ^2/64 ≤ energy (centered f w t) (restrictTo Q u) (restrictTo P v) := by
  obtain ⟨hx,hh⟩ := portion hf.pos.le hf.tol.le hμ hl he
  have h₀ := hh.trans (after hf hu hv hq hp hx)
  suffices h : edge f w u v Q P ≤
      4*energy (centered f w t) (restrictTo Q u) (restrictTo P v) by linarith only [h,h₀]
  rw [edge,energy,← times]
  apply PairLaw.mono
  intro i
  rw [← times]
  apply PairLaw.mono
  intro y
  rw [← mul_assoc (4:ℝ),← mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cell f w i y ht) (test_nonneg _ _)) (test_nonneg _ _)

end LogRank.PairCut
