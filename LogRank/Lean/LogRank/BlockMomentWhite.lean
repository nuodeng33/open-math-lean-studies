module

public import LogRank.BlockMomentChart
public import LogRank.PeriodHalve

/-! Every Boolean table has an isotropic list in exactly the real dimension of its sign rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm PairLaw
variable {s t l α β ρ γ : ℝ}


variable [Fintype Y] [Nonempty Y]

theorem scaled [Fintype I] [DecidableEq I] (M : Matrix Y I ℝ) (hM : Mᵀ*M = 1)
    (v w : I → ℝ) :
    mean (fun y => (v ⬝ᵥ (√(Fintype.card Y:ℝ) • M y)) *
      (w ⬝ᵥ (√(Fintype.card Y:ℝ) • M y))) = v ⬝ᵥ w := by
  have hh : (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ w := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hM,one_mulVec]
  rw [as_sum,← hh,div_eq_iff (by positivity),show (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = ∑ y, (M *ᵥ v) y * (M *ᵥ w) y from rfl,sum_mul]
  apply sum_congr rfl
  intro y _
  simp only [dotProduct_smul,smul_eq_mul,dotProduct_comm v (M y),dotProduct_comm w (M y)]
  change _ = (M y ⬝ᵥ v)*(M y ⬝ᵥ w)*_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity),mul_comm]

variable [Fintype X]

theorem coordinates (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (B : Y → I → ℝ),
      Fintype.card I = (Paths.signed f).rank ∧ Chart f a B (height r) := by
  let U := LinearMap.range ((Paths.signed f)ᵀ).mulVecLin
  obtain ⟨F⟩ := Angle.frameOfSpace U
  let s := √(Fintype.card Y:ℝ)
  have hp : 0 < s := by unfold s; positivity
  have h₀ : Fintype.card (Fin (Module.finrank ℝ U)) = (Paths.signed f).rank := by
    rw [Fintype.card_fin]
    unfold U
    rw [Matrix.finrank_range_mulVecLin,rank_transpose]
  refine ⟨_,inferInstance,(fun i => s⁻¹ • (F.Bᵀ *ᵥ Paths.signed f i)),
    (fun y => s • F.B y),h₀,⟨?_,?_,?_⟩⟩
  · rw [h₀]
    exact (Paths.signed_rank f).trans
      ((Nat.succ_le_succ hr).trans (lt_two_height r))
  · intro i y
    have hm : Paths.signed f i ∈ U := ⟨Pi.single i 1,mulVec_single_one _ _⟩
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      mul_inv_cancel_left₀ hp.ne',F.evaluate hm]
  exact scaled _ (Periods.orthonormal F)

end LogRank.BlockMoment
