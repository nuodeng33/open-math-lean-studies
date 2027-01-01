module

public import LogRank.PulseMean

/-! Inverse form of the one-sided matching obstruction, with no loss in output dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {U V : Finset Y}
    {v : Y → H → ℝ} {w : Y → L → ℝ}
    {B : Y → Matrix H L ℝ} {c : Y → Z → ℝ}

theorem inverse (hs : Frost.Scale d e t)
    (hr : Fintype.card H ≤ t^e) (hz : Fintype.card Z ≤ t^e)
    (h : Regular ((t:ℝ)^(4*d+16)) v U) (hQ : Contractive Q)
    (hv : ∀ i ∈ U, v i ⬝ᵥ v i = 1) (hw : ∀ i ∈ U, w i ⬝ᵥ w i = 1)
    (ha : ∀ i ∈ U, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i ∈ U, opLE (B i) 2)
    (hc : ∀ i ∈ U, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ c i) :
    ((t:ℝ)^(2*d+30))⁻¹ / 2 ≤
      avg U (fun i => avg U (fun j => test Q (tens (v i) (w j)))) := by
  by_contra! hbad
  rw [avg_comm U U (fun i j => test Q (tens (v i) (w j)))] at hbad
  have ht := hs.pos
  obtain ⟨V,hV,hn,hp⟩ := halve (δ := ((t:ℝ)^(2*d+30))⁻¹) h.1
    (fun j _ => avg_nonneg (U := U) (fun i _ => test_nonneg Q (tens (v i) (w j))))
    (by positivity) hbad.le
  have hlarge : (U.card:ℝ) ≤ 2 * V.card := by exact_mod_cast hn
  have hne : V.Nonempty := card_pos.mp (by have := h.1.card_pos; omega)
  refine Lens.Left.no_tests hs (le_refl (t^e)) hne hQ
    ((mass_output hQ).trans (Nat.cast_le.mpr hz))
    ((list_rank_dim (fun i : V => v i)).trans hr)
    (fun i => hv i (hV i.property)) (fun i => hw i (hV i.property))
    (fun i => ha i (hV i.property)) (fun i => hb i (hV i.property))
    (fun i => hc i (hV i.property)) (fun i => hf i (hV i.property)) ?_
  intro j
  refine (Aim.section_tail hs h hQ hV (hw j (hV j.property)) (hp j j.property)).trans ?_
  rw [mul_right_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right hlarge (exp_pos _).le

end LogRank.Pulse
