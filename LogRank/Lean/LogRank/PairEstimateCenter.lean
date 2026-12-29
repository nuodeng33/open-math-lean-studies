module

public import LogRank.PairEstimateSparsePower

/-! Center the indicator on the full pair before discarding exceptional columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairEstimate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle hiding restrictTo tiny
open Real Moment JointPick PairLaw PairBand PairMoment PairBlock PairCut
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}
variable [Fintype I] {v : Matrix X I ℝ} {P : Y → Matrix I I ℝ}

variable {i x : X}

theorem centered_le (hf : Surface f w p δ n) (i : X) (y : Y) :
    |centered f w p i y| ≤ 1 := by
  rw [PairLaw.centered,abs_le]
  constructor <;> linarith only [hf.pos,hf.half,hit_le f w i y,hit_nn f w i y]

def central (f : X → Y → Bool) (w : Bool) (p δ : ℝ) (i x : X) (y : Y) :=
  ind (good (Function.swap f) w p δ) y * (centered f w p i y * centered f w p x y)

theorem central_le (hf : Surface f w p δ n) (i x : X) (y : Y) :
    |central f w p δ i x y| ≤ 1 := by
  have h := mul_le_mul (centered_le hf i y) (centered_le hf x y)
    (abs_nonneg _) zero_le_one
  rw [central,abs_mul,abs_mul,abs_of_nonneg (ind_nn _ _)]
  rw [mul_one] at h
  exact (mul_le_of_le_one_right (ind_nn _ _) h).trans (ind_le _ _)

theorem centering [Nonempty X] [Nonempty Y] (hf : Surface f w p δ n)
    (hi : i ∈ good f w p δ) (he : i ∉ exceptions f w p δ x) :
    |mean (central f w p δ i x)| ≤ 7*δ := by
  let g := fun y => centered f w p i y * centered f w p x y
  have hg (y : Y) : |g y| ≤ 1 := by
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (centered_le hf x y)).trans (centered_le hf i y)
  let T := good (Function.swap f) w p δ
  have hl : mean (central f w p δ i x) = mean g - mean (fun y => ind Tᶜ y*g y) := by
    rw [← diff]
    apply eq_of
    intro y
    change ind T y*g y = g y-ind Tᶜ y*g y
    by_cases hy : y ∈ T <;> simp [ind,hy]
  have ht : |mean (fun y => ind Tᶜ y*g y)| ≤ 4*δ := by
    apply (abs_mean _).trans
    have hv : mean (ind Tᶜ) ≤ 4*δ := (chance _).le.trans hf.swap.few
    apply le_trans _ hv
    apply PairLaw.mono
    intro y
    rw [abs_mul,abs_of_nonneg (ind_nn _ _)]
    exact mul_le_of_le_one_right (ind_nn _ _) (hg _)
  rw [hl]
  apply (abs_sub _ _).trans
  have hv : |mean g| ≤ 3*δ*p := hf.correlation hi he
  linarith only [hv,ht,mul_le_mul_of_nonneg_left hf.half hf.tol.le,hf.tol]

end LogRank.PairEstimate
