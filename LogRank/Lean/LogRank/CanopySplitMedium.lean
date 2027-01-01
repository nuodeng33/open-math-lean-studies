module

public import LogRank.CanopySplitProbe

/-! Only the span of the middle spectral band enters the directional tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopySplit

open Finset Matrix Real Angle Moment
open scoped Classical

open Jet Module

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
  {K d e g p q : ℕ} {R : ℝ} {U : Finset Y} {x : Y → H → ℝ}
  {Q : Matrix Z (H × L) ℝ} {A B P D : Matrix L L ℝ}

theorem middle_tail
    (hx : Canopy.ThinCloud K R U x) (hq : Contractive Q)
    (hc : Decomp (rightShape Q)ᵀ (R / (K:ℝ)^4000) ((K:ℝ)^2400) A B P D)
    (ha : 0 ≤ R / (K:ℝ)^4000)
    (w : L → ℝ) (hw : w ∈ LinearMap.range P.mulVecLin) (hu : w ⬝ᵥ w ≤ 1) :
    (∑ i ∈ U, if 4/(K:ℝ)^4000 < test Q (tens (x i) w) then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000) := by
  have hs : Contractive (sectionAt Q w) := by
    intro y
    rw [← section_test]
    apply (hq _).trans
    rw [tens_sq]
    exact mul_le_of_le_one_right (Angle.nn _) hu
  have hm : mass (sectionAt Q w) ≤ R / (K:ℝ)^4000 := by
    rw [section_mass]
    obtain ⟨v,rfl⟩ := hw
    exact (hc.middle v).trans (mul_le_of_le_one_right ha hu)
  simp_rw [section_test]
  exact hx.tail _ hs hm

theorem observed (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : q+p+2400 ≤ e) (hH : Fintype.card H ≤ K^q)
    (hx : Canopy.ThinCloud K R U x) (hq : Contractive Q) (hm : mass Q ≤ (K:ℝ)^p)
    (hc : Decomp (rightShape Q)ᵀ (R / (K:ℝ)^4000) ((K:ℝ)^2400) A B P D)
    (ha : 0 ≤ R / (K:ℝ)^4000) :
    (∑ i ∈ U, if ∃ v : L → ℝ,
      1/(K:ℝ)^2400*test P v < test Q (tens (x i) (P *ᵥ v)) then (1:ℝ) else 0)
        < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  let W := LinearMap.range P.mulVecLin
  obtain ⟨F⟩ := frameOfSpace W
  obtain ⟨n,hn,E,y,hE,hy,hv⟩ := PrismLift.compress Q hq x F
  have hp : finrank ℝ W ≤ K^(p+2400) := by
    rw [show W = _ from rfl,Matrix.finrank_range_mulVecLin]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,pow_add]
    have ht := hc.dim
    rw [mass_trans,rightShape_mass] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hh := (PaneFlow.list_bound x).trans hH
  have hk : 1 ≤ K := hb.pos
  have hl : Fintype.card (Fin (listRank x)) ≤ K^e := by
    rw [Fintype.card_fin]
    exact hh.trans (pow_le_pow_right₀ hk (by omega))
  have hr : Fintype.card (Fin (finrank ℝ W)) ≤ K^e := by
    rw [Fintype.card_fin]
    exact hp.trans (pow_le_pow_right₀ hk (by omega))
  have ho : Fintype.card (Fin n) ≤ K^e := by
    rw [Fintype.card_fin]
    apply (hn.trans (Nat.mul_le_mul hh hp)).trans
    rw [← pow_add,← Nat.add_assoc]
    exact pow_le_pow_right₀ hk hd
  have hu : ∀ i ∈ U, y i ⬝ᵥ y i ≤ 1 := fun i hi => (hy i).trans_le (hx.unit i hi)
  have ht := FacetFlow.directional hK he hb hx.nonempty hl hr ho hE hu
  have ht' : (∑ i ∈ U, if PaneFlow.Bad K E (y i) then (1:ℝ) else 0)
      < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
    apply ht
    intro w hw
    simp_rw [hv]
    exact middle_tail hx hq hc ha _ (frame_mem F w) ((dim_frame_basis F w).trans_eq hw)
  refine lt_of_le_of_lt (sum_le_sum ?_) ht'
  intro i _
  split
  · rename_i bad
    have hf : PaneFlow.Bad K E (y i) := by
      by_contra hf
      obtain ⟨v,hv'⟩ := bad
      have hw : P *ᵥ v ∈ W := ⟨v,rfl⟩
      have hj := right_le (Q := E) (x := y i) (a := 1/(K:ℝ)^2400)
        (fun w hw => le_of_not_gt fun h => hf ⟨w,hw,h⟩) (F.Bᵀ *ᵥ (P *ᵥ v))
      rw [hv,F.bill hw,mulVec_mulVec,
        show (F.B * F.Bᵀ) *ᵥ (P *ᵥ v) = P *ᵥ v from F.fix hw] at hj
      exact hv'.not_ge hj
    rw [ite_eq_left hf]
  split <;> norm_num

end LogRank.CanopySplit
