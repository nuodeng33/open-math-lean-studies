module

public import LogRank.AimTail

/-! Turn section bounds into a uniform estimate on at least half the labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Aim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d e r t : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y} {v : Y → H → ℝ}
    {A : Y → Matrix H I ℝ} {S : Matrix L I ℝ}

theorem restrict_rank (v : Y → H → ℝ) (V : Finset Y) :
    listRank (fun i : V => v i) ≤ listRank v := by
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i,rfl⟩

theorem good_half (hr : r ≤ t^e) (hs : Frost.Scale d e t)
    (h : Regular ((t:ℝ)^(4*d+16)) v U) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (hvr : listRank v ≤ r) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      avg U (fun i => test Q (tens (v i) w)) ≤ ((t:ℝ)^(2*d+30))⁻¹) :
    U.card ≤ 2 * (small U A v S ((t^d:ℕ):ℝ)⁻¹).card := by
  by_contra! hbad
  let V := U.filter fun i => ¬ Good (A i * Sᵀ) (v i) ((t^d:ℕ):ℝ)⁻¹
  have hV : V ⊆ U := filter_subset _ _
  have hc : (small U A v S ((t^d:ℕ):ℝ)⁻¹).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hlarge : (U.card:ℝ) ≤ 2 * V.card := by
    exact_mod_cast (show U.card ≤ 2 * V.card by omega)
  have hne : V.Nonempty := card_pos.mp (by omega)
  have hwit (i : V) := normalize hs.pos (mem_filter.mp i.property).2
    (hb i (hV i.property)) (he i (hV i.property))
  choose w B c hw ha hB hcost hfit using hwit
  apply Lens.Left.no_tests hs hr hne hQ hm ((restrict_rank v V).trans hvr)
    (fun i => hv i) hw ha hB hcost hfit
  intro j
  refine (section_tail hs h hQ hV (hw j) (hp _ (hw j))).trans ?_
  rw [mul_right_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right hlarge (exp_pos _).le

end LogRank.Aim
