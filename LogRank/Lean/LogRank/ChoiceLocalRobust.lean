module

public import LogRank.ChoiceLocalSelect

/-! A common pair of easy coordinates rules out even arbitrary perturbed responses on the two retained sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

variable [Fintype D] [Nonempty D] [Fintype T] [Nonempty T] [Fintype I]
  {a : T → D → D → ℝ} {u : Fin m}
  [Fintype J] {v : Fin m} {g : T → D → D → ℝ}
  {U V : Finset (Words m (T × D))} {P : Matrix ↥U I ℝ} {Q : Matrix ↥V J ℝ}

theorem robust (ha : Family a) (hg : Family g)
    (hM : 0 < M) (hs : M / Real.sqrt (Fintype.card T:ℝ) ≤ 1/8)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hu : Easy M (pad U P) u) (hv : Easy M (pad V Q) v)
    {F : ↥U → ↥V → ℝ} (ht : 0 ≤ t) (hl : Lift F P Q t)
    (hε : 0 ≤ ε) (he : ∀ i j, |Real.sqrt (Fintype.card D:ℝ) *
      (readAt a u i.val ⬝ᵥ readAt g v j.val) - F i j| ≤ ε) :
    Real.sqrt (Fintype.card D:ℝ)*(3/4-ε) ≤ t := by
  obtain ⟨X,_,_,l,hd⟩ := select ha hM hs hp hu
  obtain ⟨Y,_,_,r,hc⟩ := select hg hM hs hq hv
  let A := fun i => readAt a u (l i).val
  let B := fun j => readAt g v (r j).val
  have h₁ (i : X) : A i ⬝ᵥ A i = 1 := ha.unit _ _
  have h₂ (j : Y) : B j ⬝ᵥ B j = 1 := hg.unit _ _
  have h := SlotDual.robust h₁ h₂ (P := P.submatrix l id) (Q := Q.submatrix r id)
    (fun i => hp (l i)) (fun j => hq (r j))
    (F := fun i j => Real.sqrt (Fintype.card D:ℝ) * (A i ⬝ᵥ B j))
    (Real.sqrt_nonneg _) (fun _ _ => rfl) ht (ProductRate.pull hl l r) hε
    (fun i j => he (l i) (r j))
  have hh : (3:ℝ)/4 ≤ 1 - (SlotMix.deviation A (P.submatrix l id) +
      SlotMix.deviation B (Q.submatrix r id))/2 := by
    unfold A B
    linarith only [hd,hc]
  linarith only [h,mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (Fintype.card D:ℝ))]

end LogRank.ChoiceLocal
