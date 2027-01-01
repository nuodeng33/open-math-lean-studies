module

public import LogRank.PrismLiftImage

/-! Separate ranks for the two matrix lists. The physical dimensions need no bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

open Module
variable {R : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ} {z : Y → Z → ℝ}

theorem transfer_separate {r : ℕ} (hx : Excluded K e U) (hK : 0 < K)
    (he : q+r+2400 ≤ e) (hU : U.Nonempty) (hQ : Contractive Q)
    (hRr : listRank (fun i => flat (R i)) ≤ K^q)
    (hBr : listRank (fun i => flat (B i)) ≤ K^r)
    (hR : ∀ i ∈ U, Angle.mass (R i) ≤ 1) (hz : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1)
    (hb : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ z i)
    (htail : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if 4/(K:ℝ)^4000 < probe Q (R i) w then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000)) :
    (∑ i ∈ U, if ¬ opLE ((R i)ᵀ * B i) (2/(K:ℝ)^1200) then (1:ℝ) else 0)
        < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  obtain ⟨W,P,hw,hcut⟩ := right_family hK hBr
  obtain ⟨n,hn,D,x,hD,hx',hval⟩ := compress _ (vector_short hQ I)
    (fun i => flat (R i)) P
  simp only [vector_value] at hval
  have hleft : listRank (fun i => flat (R i)) ≤ K^e :=
    hRr.trans (pow_le_pow_right₀ (show 1 ≤ K from hK) (by omega))
  have hright : finrank ℝ W ≤ K^e :=
    hw.trans (pow_le_pow_right₀ (show 1 ≤ K from hK) (by omega))
  have hout : n ≤ K^e := by
    apply (hn.trans (Nat.mul_le_mul hRr hw)).trans
    rw [← pow_add]
    have hm : q + (r + 2400) ≤ e := by rwa [← Nat.add_assoc]
    exact pow_le_pow_right₀ (show 1 ≤ K from hK) hm
  by_contra! hbad
  apply hx (v := x) (Q := D)
  refine ⟨hU,?_,?_,?_,hD,?_,tail hval htail,?_⟩
  · simpa only [Fintype.card_fin] using hleft
  · simpa only [Fintype.card_fin] using hright
  · simpa only [Fintype.card_fin] using hout
  · intro i hi
    rw [hx',flat_mass]
    exact hR i hi
  apply hbad.trans
  apply sum_le_sum
  intro i hi
  split
  · rename_i hg
    have hh : PaneFlow.Bad K D (x i) := by
      by_contra hno
      exact hg (recover (hval i) (hR i hi) (hb i hi) (hz i hi)
        (hcut i (response_unit hQ (hb i hi) (hz i hi))) hno)
    rw [ite_eq_left hh]
  split <;> norm_num

end LogRank.PrismLift
