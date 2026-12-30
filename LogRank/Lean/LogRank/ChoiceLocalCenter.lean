module

public import LogRank.ChoiceLocalRecover
public import LogRank.ChoiceWeight
public import LogRank.ChoiceVariance

/-! Replace the queried coordinate by an independent letter before centering. The mass of the support pays for the deviation. -/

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
  {P : Matrix (Words m (T × D)) I ℝ}

def readAt (a : T → D → D → ℝ) (u : Fin m) (x : Words m (T × D)) :=
  a (x u).1 (x u).2

omit [Fintype I] in
theorem centered_at (a : T → D → D → ℝ) (u : Fin m)
    (P : Matrix (Words m (T × D)) I ℝ) :
    density (SlotMix.signal (readAt a u) P) - white D ⊗ₖ density P =
      meanMat (fun z => centered a z ⊗ₖ density (child P u z)) := by
  let e := fun (z : T × D) (v : Words m (T × D)) => Function.update v u z
  ext i j
  change _ = mean (fun z => centered a z i.1 j.1 * density (P.submatrix (e z) id) i.2 j.2)
  rw [← dev_entry]
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.kroneckerMap_apply,Matrix.kroneckerMap_apply,
    density_entry,density_entry,density_entry,density_entry]
  simp only [mean_prod (X := T × D) (Y := Words m (T × D))]
  congr 1
  · rw [← refresh u (fun w =>
      SlotMix.signal (readAt a u) P w i * SlotMix.signal (readAt a u) P w j)]
    simp [SlotMix.signal,readAt,samples,rowsAt,e]
  congr 1
  exact (refresh u (fun w => P w i.2 * P w j.2)).symm

theorem center_bound (ha : Family a) (hp : 0 < M)
    (hs : M / Real.sqrt (Fintype.card T:ℝ) ≤ 1/8)
    (he : SlotSmooth.error M P (child P u) ≤ ChoiceWeight.total P/16384) :
    SlotMix.deviation (readAt a u) P ≤ ChoiceWeight.total P/4 := by
  rw [SlotMix.deviation,centered_at]
  exact ChoiceVariance.small ha hp hs (child_total P u) he

end LogRank.ChoiceLocal
