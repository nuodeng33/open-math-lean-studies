module

public import LogRank.PairEstimateCenter

/-! On a denser color the centered mixed block is a scalar multiple of a signed covariance. Its fourth moment is small. -/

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

theorem scalar (u : Matrix Y Z ℝ) (g : Y → ℝ) (c : ℝ) :
    mass (PairMoment.outer u u (fun y => c*g y)) = c^2 * mass (PairMoment.outer u u g) := by
  rw [PairMoment.fourth,PairMoment.fourth,← times]
  apply eq_of
  intro j
  rw [← times]
  exact eq_of fun _ => by ring

theorem identify (u : Matrix Y Z ℝ) (v : Matrix X I ℝ)
    (hi : i ∈ good f w p δ) (hx : x ∈ good f w p δ) :
    mass (moment (centered f w p) (restrictTo (direct Z f w p δ) u)
      (restrictTo (direct I (Function.swap f) w p δ) v) i x) =
      (v i ⬝ᵥ v x)^2 * mass (PairMoment.outer u u (central f w p δ i x)) := by
  have hh (j : X) (hj : j ∈ good f w p δ) : restrictTo (direct Z f w p δ) u j = u := by
    ext y k
    simp [restrictTo,direct,PairBand.send,hj]
  have he : coefficient (centered f w p) (restrictTo (direct I (Function.swap f) w p δ) v)
      i x = fun y => (v i ⬝ᵥ v x)*central f w p δ i x y := by
    funext y
    change centered f w p i y * centered f w p x y * (direct I (Function.swap f) w p δ y *ᵥ v i ⬝ᵥ
      direct I (Function.swap f) w p δ y *ᵥ v x) = _
    by_cases hy : y ∈ good (Function.swap f) w p δ
    · simp [direct,central,ind,hy];ring
    simp [direct,central,ind,hy]
  rw [moment,hh i hi,hh x hx,he,scalar]

theorem dense [Nonempty X] [Nonempty Y] (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hv : Band v b μ (δ^2) n) :
    PairBlock.fourth (centered f w p) (restrictTo (direct Z f w p δ) u)
      (restrictTo (direct I (Function.swap f) w p δ) v) ≤
      b*(a*(7*δ+2*δ^2+4*tiny n)) + 2*tiny n := by
  have ha := hu.pos
  have hδ := hf.tol
  have hn := tiny_pos n
  let c := a*(7*δ+2*δ^2+4*tiny n)
  have hc : 0 ≤ c := by unfold c;positivity
  have h := aggregate hf hu.unit hv.unit (plain f w p δ u)
    (plain (Function.swap f) w p δ v) (centered_le hf)
    (g := fun i x => (v x ⬝ᵥ v i)^2*c) (fun _ _ => mul_nonneg (sq_nonneg _) hc)
  have h₀ : mean (fun x => mean (fun i => (v x ⬝ᵥ v i)^2*c)) ≤ b*c := by
    simp only [times']
    exact mul_le_mul_of_nonneg_right (hv.flat.product hv.pos.le hv.unit) hc
  apply le_trans _ (add_le_add_left h₀ (2*tiny n))
  apply h
  intro i hi x hx he
  rw [identify u v hi hx,dotProduct_comm (v i)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (PairMoment.signed hu (sq_nonneg _) (central_le hf i x)).trans
  unfold c
  gcongr
  exact centering hf hi he

end LogRank.PairEstimate
