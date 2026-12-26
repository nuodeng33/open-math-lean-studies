import DoubleChartKernel
import Mathlib.LinearAlgebra.Matrix.Rank

open MF25.DoubleOrbit.Chart
namespace MF25.PrefixFreedom
noncomputable section
variable {n : ℕ}

def suffixIndex (n h : ℕ) (i : Fin (n-h)) : Fin n := ⟨h+i.val,by omega⟩

/-- The first h parameters can change the cut space. The remaining
coordinates control the continuation and the linear readout. -/
def RankPair (e : Term n) (h f s : ℕ) : Prop :=
  (Jac ℝ e).rank=f ∧ ((Jac ℝ e).submatrix id (suffixIndex n h)).rank=s

lemma witness_rank {e : Term n} {R : Matrix (Fin n) (Fin n) (ZMod 127)}
    (h : ℕ) (inv : Jac (ZMod 127) e * R = 1) : RankPair e h n (n-h) := by
  have hn : (Jac ℤ e).det ≠ 0 := by
    intro hz
    have ez := congrArg Matrix.det inv
    rw [Matrix.det_mul,←jac_map (Int.castRingHom (ZMod 127)),←RingHom.map_det,hz,map_zero,
      zero_mul,Matrix.det_one] at ez
    exact (by decide : (0:ZMod 127) ≠ 1) ez
  have hr : (Jac ℝ e).det ≠ 0 := by
    rw [←jac_map (Int.castRingHom ℝ),←RingHom.map_det]
    exact Int.cast_ne_zero.mpr hn
  have hl := Matrix.linearIndependent_cols_of_det_ne_zero hr
  have hin : Function.Injective (suffixIndex n h) := by
    intro i j he
    have eq := congrArg Fin.val he
    apply Fin.ext
    exact Nat.add_left_cancel eq
  have small : LinearIndependent ℝ ((Jac ℝ e).submatrix id (suffixIndex n h)).col :=
    hl.comp _ hin
  exact ⟨(Matrix.vecMul_surjective_iff_rank_eq_card.mp hl.vecMul_surjective).trans
    (Fintype.card_fin n),(Matrix.vecMul_surjective_iff_rank_eq_card.mp small.vecMul_surjective).trans
    (Fintype.card_fin (n-h))⟩

#print axioms witness_rank
end
end MF25.PrefixFreedom
