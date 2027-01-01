module

public import LogRank.GlideAimPrepare

/-! Use the amplified asymmetric matching test on a large set of bad labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d E r t u k : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y} {v : Y → H → ℝ}
    {A : Y → Matrix H I ℝ} {S : Matrix L I ℝ}

theorem good_half (hr : r ≤ u^E) (hs : Room d E u t k)
    (h : Regular ((t:ℝ)^(4*d+16)) v U) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (hvr : listRank v ≤ r) (hQ : Contractive Q)
    (hspan : listRank (fun i => flat (A i)) ≤ r)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      avg U (fun i => test Q (tens (v i) w)) ≤ ((t:ℝ)^(2*d+30))⁻¹) :
    U.card ≤ 2 * (small U A v S ((t^d:ℕ):ℝ)⁻¹ k).card := by
  by_contra! hbad
  let V := U.filter fun i => ¬ Good (A i * Sᵀ) (v i) ((t^d:ℕ):ℝ)⁻¹ k
  have hV : V ⊆ U := filter_subset _ _
  have hc : (small U A v S ((t^d:ℕ):ℝ)⁻¹ k).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hlarge : (U.card:ℝ) ≤ 2 * V.card := by
    exact_mod_cast (show U.card ≤ 2 * V.card by omega)
  have hne : V.Nonempty := card_pos.mp (by omega)
  have hwit (i : V) := normalize hs.pos (mem_filter.mp i.property).2
    (hb i (hV i.property)) (he i (hV i.property))
  choose B c hw ha hB hcost hfit using hwit
  let w : Y → L → ℝ := fun i => response (A i * Sᵀ) (v i)
  have hwr : listRank w ≤ u^(E+E) := by
    rw [pow_add]
    exact (Slalom.ranks A v S (fun i => (Aim.level (A i * Sᵀ) (v i))⁻¹) 1
      (hspan.trans hr) (hvr.trans hr)).2
  apply Slalom.no_tests_power hne hQ hs.base hs.precision hs.powers
    ((Aim.restrict_rank v V).trans (hvr.trans hr)) ((Aim.restrict_rank w V).trans hwr)
    (fun i => hv i) hw ha hB hcost hfit
  intro j
  refine (section_tail hs h hQ hV (hw j) (hp _ (hw j))).trans ?_
  rw [mul_right_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right hlarge (exp_pos _).le

end LogRank.GlideAim
