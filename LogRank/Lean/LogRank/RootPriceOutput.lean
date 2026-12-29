module

public import LogRank.RootPriceSlope

/-! Compute the actual covariance change by averaging the new Gram matrices over the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype Y]
  {a : I → ℝ} {b : Matrix Y I ℝ} {P : Matrix I U ℝ}
variable [Fintype X] {R : X → Matrix I U ℝ} {v : X → Matrix Y I ℝ}

def scale (a : I → ℝ) (i : I) := Real.sqrt (a i ^ 3)

def update (a : I → ℝ) (R : X → Matrix I U ℝ) :=
  let D := diagonal (scale a)
  D * ((Fintype.card X:ℝ)⁻¹ • ∑ x, R x * (R x)ᵀ) * Dᵀ

theorem update_psd (a : I → ℝ) (R : X → Matrix I U ℝ) : (update a R).PosSemidef := by
  apply Angle.sandwich
  apply PosSemidef.smul _ (show 0 ≤ (Fintype.card X:ℝ)⁻¹ by positivity)
  have h (x : X) : (R x * (R x)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (R x)
  exact posSemidef_sum _ (fun x _ => h x)

theorem update_entry (a : I → ℝ) (R : X → Matrix I U ℝ) (i j : I) :
    update a R i j = scale a i * scale a j * mean (fun x => R x i ⬝ᵥ R x j) := by
  dsimp only [update]
  rw [diagonal_transpose,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,as_sum]
  simp only [Matrix.mul_apply,transpose_apply,dotProduct]
  ring

theorem update_diag (ha : ∀ i, 0 ≤ a i) (R : X → Matrix I U ℝ) (i : I) :
    update a R i i = a i ^ 3 * mean (fun x => R x i ⬝ᵥ R x i) := by
  rw [update_entry,scale,Real.mul_self_sqrt (pow_nonneg (ha i) _)]

def next (a : I → ℝ) (R : X → Matrix I U ℝ) := roots (StatePick.see (update_psd a R))

theorem shrink (ha : ∀ i, 0 ≤ a i) (hs : 0 < s)
    (h : total a R ≤ s^3*budget a) :
    budget (next a R) ≤ s^2*budget a := by
  refine drops _ hs ha (update_diag ha R) ?_
  unfold total energy at h
  simp_rw [sum_out,times] at h
  exact h

end LogRank.RootPrice
