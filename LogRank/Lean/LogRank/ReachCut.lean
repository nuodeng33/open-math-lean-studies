module

public import LogRank.ReachCutGrowth
public import LogRank.ReachCutTransfer
public import LogRank.ReachCutCosts
public import LogRank.DriftCut

/-! A supported test at an exact power, retaining both operator estimates with explicit costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ReachCut

open Finset Real Matrix Jet Moment
open scoped Classical

variable {K e q r r₀ d p t g B a : ℕ}

variable {H I J Y : Type} [Fintype H] [Fintype I] [Fintype J] {T : Finset Y}

theorem Ready.supported (h : Ready d e g K p) (hr : r₀ ≤ K^p)
    (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r₀) :
    ∃ U ⊆ T, ∃ P : Matrix H H ℝ, U.Nonempty ∧ Angle.mass P ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H ((r₀+1)^2*K^16001) → P i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ (K:ℝ)^210007 ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((K:ℝ)^4001)⁻¹) →
      U.card ≤ 4 * (U.filter (fun i => opLE (A i * Sᵀ) ((K:ℝ)^1000)⁻¹ ∧
        opLE ((R i)ᵀ * (A i * Sᵀ)) (3/(K:ℝ)^1200))).card := by
  have hk := h.pos
  obtain ⟨U,hs,P,hu,hP,hz,hfee,ht⟩ :=
    DriftCut.supported A R h.large h.eighth h.budget (h.room hr) h.loss_pos (h.initial r₀)
      (accuracy r₀ K) hT hA hR har
  refine ⟨U,hs,P,hu,hP,?_,hfee.trans (h.fee hr),?_⟩
  · intro i j hj
    exact hz i j (fun hmem => hj (support_mono H (h.width r₀) hmem))
  intro L Z _ _ Q S hQ hS b hunit he hp
  have hh := ht L Z Q S hQ hS b hunit he
    (fun w hw => (hp w hw).trans (inv_anti₀
      (by have := PrismSweep.scale_pos (d := d) (h.room hr).scale.pos; positivity)
      h.scale))
  rw [h.power,Nat.cast_pow] at hh
  refine hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hui,hfirst,hsecond⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hui,hfirst,op_mono (by unfold loss; positivity) hsecond h.response⟩

end LogRank.ReachCut
