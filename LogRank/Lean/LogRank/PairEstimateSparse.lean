module

public import LogRank.PairEstimateAverage

/-! For a rare color, control the matrix of a whole intersection by either of its neighborhood cuts. -/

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

variable [Nonempty X] [Nonempty Y] {i x : X} {y : Y}

omit [Nonempty X] [Nonempty Y] in
theorem short_row (h : LocalCuts f w p δ a u Q) (hf : Surface f w p δ n)
    (ha : 0 ≤ a) (hi : i ∈ good f w p δ) {g : Y → ℝ} (hg : ∀ y, g y ≤ hit f w i y) :
    Major u (Q i) g (4*a*p) := by
  intro z
  have hx : mean (fun y => g y*(z ⬝ᵥ Q i *ᵥ u y)^2) ≤
      mean (fun y => hit f w i y*(z ⬝ᵥ Q i *ᵥ u y)^2) :=
    PairLaw.mono fun y => mul_le_mul_of_nonneg_right (hg y) (sq_nonneg _)
  rw [on_edges] at hx
  have he := hx.trans (mul_le_mul_of_nonneg_left
    ((h.control i hi).ray_bound z) (deg_nn _ _ _ _))
  have ht : deg f w univ i ≤ 2*p := by
    linarith only [(bounds hi).2,mul_le_mul_of_nonneg_right hf.small hf.pos.le,hf.pos]
  apply he.trans
  exact (mul_le_mul_of_nonneg_right ht (mul_nonneg (by positivity) (nn _))).trans_eq (by ring)

def fee (f : X → Y → Bool) (w : Bool) (v : Matrix X I ℝ) (P : Y → Matrix I I ℝ)
    (i x : X) (y : Y) :=
  hit f w i y * hit f w x y * (restrictTo P v y i ⬝ᵥ restrictTo P v y x)^2

omit [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] in
theorem fee_nn (f : X → Y → Bool) (w : Bool) (v : Matrix X I ℝ)
    (P : Y → Matrix I I ℝ) (i x : X) (y : Y) : 0 ≤ fee f w v P i x y :=
  mul_nonneg (mul_nonneg (hit_nn _ _ _ _) (hit_nn _ _ _ _)) (sq_nonneg _)

omit [Nonempty X] [Nonempty Y] in
theorem fee_le (hp : Cuts (Function.swap f) w p δ v P) (hv : UnitRows v)
    (i x : X) (y : Y) : fee f w v P i x y ≤ 1 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (side hp hv i x y) 2
  rw [sq_abs,one_pow] at he
  exact (mul_le_of_le_one_right (mul_nonneg (hit_nn _ _ _ _) (hit_nn _ _ _ _)) he).trans
    ((mul_le_of_le_one_right (hit_nn _ _ _ _) (hit_le _ _ _ _)).trans (hit_le _ _ _ _))

end LogRank.PairEstimate
