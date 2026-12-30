module

public import LogRank.ReadoutPick
public import LogRank.PhotonCharge

/-! Convert every uniform row fit on one device to unit vectors with a common signed margin. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

variable [Fintype Y]
def factor (a t : ℝ) := (1 - 2*t)^2 * log a / (4*a)

theorem realizations (D : Device Y a b) (f : X → Y → Bool) (ha : 0 ≤ a)
    (h : ∀ i, strategyErr profiles D ((bitMatrix f).row i) < t) :
    ∃ (z : X → Fin D.n ⊕ Unit → ℝ) (u : X → Fin D.m → ℝ)
      (L : Y → Matrix (Fin D.m) (Fin D.n ⊕ Unit) ℝ),
    (∀ i, z i ⬝ᵥ z i = 1) ∧ (∀ i, u i ⬝ᵥ u i = 1) ∧
    (∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v)) ∧
    (∀ y i, (L y *ᵥ z i) ⬝ᵥ (L y *ᵥ z i) ≤ 1) ∧
    ∀ y i, 1-2*t ≤ Paths.signed f i y * (u i ⬝ᵥ (L y *ᵥ z i)) := by
  choose v u hv hu hk hg using fun i => margin D f i (h i)
  let z (i : X) := Sum.elim (v i) (fun _ : Unit => √(1-v i ⬝ᵥ v i))
  let L (y : Y) := Matrix.fromCols (D.maps y) (0 : Matrix (Fin D.m) Unit ℝ)
  have he (y : Y) (w : Fin D.n ⊕ Unit → ℝ) :
      L y *ᵥ w = D.maps y *ᵥ (w ∘ Sum.inl) := by
    unfold L
    rw [Matrix.fromCols_mulVec,zero_mulVec,add_zero]
  refine ⟨z,u,L,?_,hu,?_,?_,?_⟩
  · intro i
    change (∑ j, z i j * z i j) = _
    rw [Fintype.sum_sum_type]
    change v i ⬝ᵥ v i + (∑ _ : Unit, √(1-v i ⬝ᵥ v i) * √(1-v i ⬝ᵥ v i)) = 1
    simp [Real.mul_self_sqrt (sub_nonneg.mpr (hv i))]
  · intro y w
    rw [he]
    apply (D.cost _ _).trans
    apply mul_le_mul_of_nonneg_left _ ha
    rw [dotProduct,dotProduct,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Angle.nn (w ∘ Sum.inr))
  · intro y i
    rw [he]
    exact hk i y
  · intro y i
    rw [he]
    exact hg i y

end LogRank.Readout
