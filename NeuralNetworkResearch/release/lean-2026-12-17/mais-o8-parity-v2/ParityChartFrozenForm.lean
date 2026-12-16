import ParityChartSignedDeriv
import ParityJac
import ParitySegment
/-! # The sign-flipped physical derivative has a positive quadratic form. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine

def flipRow : (ℝ × Hidden) →L[ℝ] (ℝ × Hidden) :=
  (-(ContinuousLinearMap.fst ℝ ℝ Hidden)).prod (ContinuousLinearMap.snd ℝ ℝ Hidden)

def flipState : State →L[ℝ] State :=
  ContinuousLinearMap.pi (fun j =>
    flipRow.comp (ContinuousLinearMap.proj (φ:=fun _ : Fin 1 => ℝ × Hidden) (R:=ℝ) j))

def flip4 : Flat 1 →L[ℝ] Flat 1 :=
  (coords 1).toContinuousLinearMap.comp (flipState.comp (coords 1).symm.toContinuousLinearMap)

theorem flipState_spec (S : State) : a (flipState S) = -a S ∧ u (flipState S) = u S := ⟨rfl,rfl⟩

theorem flipState_zero (S : State) : flipState S 0 = (-(S 0).1,(S 0).2) := rfl

theorem flip4_inner (U W : State) :
    ⟪coords 1 U,flip4 (coords 1 W)⟫ = ⟪coords 1 W,coords 1 (flipState U)⟫ := by
  change ⟪coords 1 U,coords 1 (flipState ((coords 1).symm (coords 1 W)))⟫ = _
  rw [ContinuousLinearEquiv.symm_apply_apply,coords_inner,coords_inner]
  simp only [Fin.sum_univ_one,flipState_zero,dotRow]
  ring

theorem frozen_signed_form {η : ℝ} {M : Finset Site} {S : State}
    (ha : a S = 0)
    (hmask : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2)
    (U : State) :
    ⟪coords 1 U,flip4 (coords 1 (Frozen.D η M S U))⟫ =
      (limitQ η (u S)-1)*a U^2 + size (u U) := by
  rw [flip4_inner,Frozen.D_eq,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,map_add,map_sum,inner_add_left,sum_inner]
  have ht : ⟪coords 1 U,coords 1 (flipState U)⟫ = -a U^2 + size (u U) := by
    rw [coords_inner]
    simp only [Fin.sum_univ_one,flipState_zero,dotRow,size,a,u]
    ring
  rw [ht]
  have hs (i : Site) :
      ⟪coords 1 (Frozen.B η M S i U),coords 1 (flipState U)⟫ =
        (η / 4 * a U^2) * (weight eps i * (max (g (u S) i) 0)^2) := by
    rw [Frozen.form η M ha i U (flipState U),(flipState_spec U).1,(flipState_spec U).2,←hmask]
    by_cases hi : i ∈ M
    · rw [if_pos hi,if_pos hi];ring
    · simp [hi]
  simp_rw [hs,←Finset.mul_sum,limitQ]
  ring

#print axioms frozen_signed_form


end MAIS.CoinLine.ParityChart
