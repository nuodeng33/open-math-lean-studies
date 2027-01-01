module

public import LogRank.PaneFlowBase
public import LogRank.CutRankRight
public import LogRank.JetAdvBlock
public import LogRank.JetProducts

/-! Fold the probe into a single test on the flattened input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

def Excluded (K e : ℕ) (U : Finset Y) : Prop :=
  ∀ {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
    {v : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}, PaneFlow.Input K e U v Q → False

def swapAux (H L I : Type) : (H × I) × L ≃ H × L × I :=
  (Equiv.prodAssoc H I L).trans (Equiv.prodCongr (Equiv.refl H) (Equiv.prodComm I L))

def vectorTest (Q : Matrix Z (H × L) ℝ) (I : Type) :=
  (advBlock Q I).submatrix (Equiv.refl (Z × I)) (swapAux H L I)

theorem vector_short (hQ : Contractive Q) (I : Type) [Fintype I] :
    Contractive (vectorTest Q I) := by
  intro v
  rw [test,vectorTest,submatrix_mulVec_equiv]
  exact ((adv_block_short hQ I) _).trans_eq (Compression.en_comp (swapAux H L I).symm _)

theorem vector_value (Q : Matrix Z (H × L) ℝ) (R : Matrix H I ℝ) (w : L → ℝ) :
    test (vectorTest Q I) (tens (flat R) w) = probe Q R w := by
  rw [test,vectorTest,submatrix_mulVec_equiv]
  change test (advBlock Q I) (tens (flat R) w ∘ (swapAux H L I).symm) = _
  rw [adv_block_test]
  rfl

end LogRank.PrismLift
