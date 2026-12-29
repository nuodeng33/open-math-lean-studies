module

public import LogRank.SlotSmoothSelect

/-! Conditional covariance roots can be approximated by uniformly bounded
left factors of a single parent root per coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotSmooth

open Finset Matrix Angle SlotEntropy PairLaw Real
open scoped Classical

theorem bound {Q D I : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype I] [DecidableEq I] {k : ℕ} (α : Matrix (Q → D) I ℝ)
    (hu : ∀ x, α x ⬝ᵥ α x = 1) (hr : α.rank ≤ 2^k) {M : ℝ}
    (hM : 4 ≤ Real.log M) (hp : 0 < M) :
    ∃ (pull : Q → D → (Q → D) → (Q → D)) (R : Q → Matrix I I ℝ)
      (T V : Q → D → Matrix I I ℝ),
      (∀ q d v, pull q d v q = d) ∧ (∀ q, (R q).PosSemidef) ∧
      (∀ q, Angle.mass (R q) = 1) ∧ (∀ q d, (T q d).PosSemidef) ∧
      (∀ q d, T q d * T q d = (Fintype.card (Q → D) : ℝ)⁻¹ •
        ((α.submatrix (pull q d) id)ᵀ * (α.submatrix (pull q d) id))) ∧
      (∀ q d, (M • (1 : Matrix I I ℝ) - (V q d)ᵀ * V q d).PosSemidef) ∧
      (∑ q, PairLaw.mean (fun d => Angle.mass (T q d - V q d * R q))) ≤
        (Fintype.card Q : ℝ)/M + 4*(1+(k:ℝ))/Real.log M := by
  obtain ⟨p,P,ha,hb,hs⟩ := SlotSmooth.select hM hp univ α hu
  let C (q : Q) (d : D) := α.submatrix (p q d) id
  refine ⟨p,fun q => (spectrum (P q)).rt,fun q d => (spectrum (C q d)).rt,
    fun q d => smooth (spectrum (C q d)) (spectrum (P q)) M,fun q => ha q (mem_univ _),
    fun _ => root_pos _,?_,fun _ _ => root_pos _,fun _ _ => StatePick.View.rt_sq _,
    fun _ _ => smooth_control _ _ hp,hs.trans ?_⟩
  · intro q
    rw [StatePick.View.rt_mass,density_trace (hb q)]
  have hl := (spectrum α).lower (density_trace hu).le ((density_rank α).trans hr)
  rw [card_univ,sub_eq_add_neg,← neg_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hl])
    (by linarith only [hM]))

end LogRank.SlotSmooth
