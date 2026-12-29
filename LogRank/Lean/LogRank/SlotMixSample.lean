module

public import LogRank.SlotMixPrice
public import LogRank.SlotSmoothBound
public import LogRank.SlotVariancePrice

/-! Average all hidden coordinates before estimating the centered signal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

open SlotVariance
variable [Fintype D] [Fintype I] [Fintype U] [Fintype T]

def rowsAt (a : T → D → D → ℝ) (U : Type) : (T × D) × U → D → ℝ :=
  fun i => a i.1.1 i.1.2

def samples (P : Matrix U I ℝ) (e : T × D → U → U) : Matrix ((T × D) × U) I ℝ :=
  P.submatrix (fun x => e x.1 x.2) id

omit [Fintype I] in
theorem dev_entry (a : T → D → D → ℝ) (P : Matrix U I ℝ)
    (e : T × D → U → U) (i j : D × I) :
    (density (signal (rowsAt a U) (samples P e)) -
      white D ⊗ₖ density (samples P e)) i j =
    mean (fun z => centered a z i.1 j.1 * density (P.submatrix (e z) id) i.2 j.2) := by
  rw [Matrix.sub_apply,Matrix.kroneckerMap_apply,density_entry,density_entry]
  simp only [mean_prod (X := T × D) (Y := U)]
  rw [← PairLaw.times,← PairLaw.diff]
  apply PairLaw.eq_of
  intro z
  rw [SlotVariance.centered,Matrix.sub_apply,vecMulVec_apply,sub_mul]
  congr 1
  · rw [density_entry,← PairLaw.times]
    apply PairLaw.eq_of
    intro u
    simp only [signal,Matrix.of_apply,samples,submatrix_apply,rowsAt,id_eq]
    ring
  rw [density_entry]
  rfl

theorem deviation_eq (a : T → D → D → ℝ) (P : Matrix U I ℝ)
    (e : T × D → U → U) {W : T × D → Matrix I I ℝ} (hw : ∀ z, (W z).PosSemidef)
    (he : ∀ z, W z * W z = density (P.submatrix (e z) id)) :
    deviation (rowsAt a U) (samples P e) =
      nuclear (meanMat (fun z => centered a z ⊗ₖ ((W z)ᵀ * W z))) := by
  unfold deviation
  congr 1
  ext i j
  rw [dev_entry]
  simp only [meanMat,Matrix.of_apply,Matrix.kroneckerMap_apply,fun z => Angle.sym (hw z),he]

end LogRank.SlotMix
