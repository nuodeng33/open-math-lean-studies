module

public import LogRank.CanopyFreeReduce

/-! Only the retained left space, middle right space and projected output enter the directional theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {U : Finset Y} {x : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B P D : Matrix L L ℝ}

variable {W : Angle.Functions H} {V : Angle.Functions Z}
    {F : Angle.Frame W} {G : Angle.Frame V}

open CanopySplit

theorem observed (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : p+2401 ≤ e) (hf : finrank ℝ W ≤ K^(p+2401)) (hg : finrank ℝ V ≤ K^(p+2401))
    (hx : ThinCloud K R U x) (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p)
    (hc : Decomp (rightShape Q)ᵀ (R / (K:ℝ)^4000) ((K:ℝ)^2400) A B P D)
    (ha : 0 ≤ R / (K:ℝ)^4000) :
    (∑ i ∈ U, if ∃ v : L → ℝ,
      1/(K:ℝ)^2400*test P v < test (reduce F G Q) (tens (F.Bᵀ *ᵥ x i) (P *ᵥ v))
      then (1:ℝ) else 0) < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  let M := LinearMap.range P.mulVecLin
  obtain ⟨J⟩ := Angle.frameOfSpace M
  let y (i : Y) := F.Bᵀ *ᵥ x i
  let E := reduce F G Q * kronecker (1 : Matrix (Fin (finrank ℝ W)) (Fin (finrank ℝ W)) ℝ) J.B
  have hE : Contractive E :=
    dim_compose (reduce_short hq F G)
      (adv_contract_kron (fun x => by simp [test]) (dim_frame_basis J))
  have hv (i : Y) (v : Fin (finrank ℝ M) → ℝ) :
      test E (tens (y i) v) = test (reduce F G Q) (tens (F.Bᵀ *ᵥ x i) (J.B *ᵥ v)) := by
    unfold E
    rw [test,← mulVec_mulVec,kron_tens,one_mulVec]
    rfl
  have hp : finrank ℝ M ≤ K^(p+2400) := by
    rw [show M = _ from rfl,Matrix.finrank_range_mulVecLin]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,pow_add]
    have ht := hc.dim
    rw [Angle.mass_trans,rightShape_mass] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hk : 1 ≤ K := hb.pos
  have hl : Fintype.card (Fin (finrank ℝ W)) ≤ K^e := by
    rw [Fintype.card_fin]
    exact hf.trans (pow_le_pow_right₀ hk hd)
  have hr : Fintype.card (Fin (finrank ℝ M)) ≤ K^e := by
    rw [Fintype.card_fin]
    exact hp.trans (pow_le_pow_right₀ hk (by omega))
  have ho : Fintype.card (Fin (finrank ℝ V)) ≤ K^e := by
    rw [Fintype.card_fin]
    exact hg.trans (pow_le_pow_right₀ hk hd)
  have hu : ∀ i ∈ U, y i ⬝ᵥ y i ≤ 1 :=
    fun i hi => ((dim_frame_basis F).trans _).trans (hx.unit i hi)
  have ht := FacetFlow.directional hK he hb hx.nonempty hl hr ho hE hu
  have ht' : (∑ i ∈ U, if PaneFlow.Bad K E (y i) then (1:ℝ) else 0)
      < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
    apply ht
    intro w hw
    simp_rw [hv]
    exact reduce_tail F G hx hq hc ha _ (frame_mem J w) ((dim_frame_basis J w).trans_eq hw)
  refine lt_of_le_of_lt (sum_le_sum ?_) ht'
  intro i _
  split
  · rename_i bad
    have hbad : PaneFlow.Bad K E (y i) := by
      by_contra hbad
      obtain ⟨v,hv'⟩ := bad
      have hw : P *ᵥ v ∈ M := ⟨v,rfl⟩
      have hj := right_le (Q := E) (x := y i) (a := 1/(K:ℝ)^2400)
        (fun w hw => le_of_not_gt fun h => hbad ⟨w,hw,h⟩) (J.Bᵀ *ᵥ (P *ᵥ v))
      rw [hv,J.bill hw,mulVec_mulVec,
        show (J.B * J.Bᵀ) *ᵥ (P *ᵥ v) = P *ᵥ v from J.fix hw] at hj
      exact hv'.not_ge hj
    rw [ite_eq_left hbad]
  split <;> norm_num

end LogRank.CanopyFree
