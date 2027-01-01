module

public import LogRank.CanopyFreeCombine

/-! Dimension-free splitting for one arbitrary physical input. -/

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

def Fault (K : ℕ) (x : Y → H → ℝ) (Q : Matrix Z (H × L) ℝ)
    (A B : Matrix L L ℝ) (i : Y) : Prop :=
  ∃ v : L → ℝ, ¬ Paid K (test Q (tens (x i) v)) (test A v) (test B v)

theorem selected (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : p+2401 ≤ e) (hr : (K:ℝ)^4000 ≤ R)
    (hx : ThinCloud K R U x) (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ A B : Matrix L L ℝ, Contractive A ∧ Contractive B ∧
      Angle.mass A ≤ Angle.mass Q * (K:ℝ)^4000 / R ∧ Angle.mass B ≤ Angle.mass Q * (K:ℝ)^2400 ∧
      (A = 0 ∨ 1 ≤ Angle.mass A) ∧
      (∑ i ∈ U, if Fault K x Q A B i then (1:ℝ) else 0) <
        (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  have hk := hb.pos
  have ha : 0 < R / (K:ℝ)^4000 :=
    div_pos (lt_of_lt_of_le (by positivity) hr) (by positivity)
  have hu : 0 < (K:ℝ)^2400 := by positivity
  obtain ⟨A,B,P,D,hA,hc⟩ := special_spectrum (rightShape Q)ᵀ ha hu
  refine ⟨A,B,hc.shortA,hc.shortB,?_,?_,hA,?_⟩
  · have h := hc.priceA
    rw [Angle.mass_trans,rightShape_mass,div_div_eq_mul_div] at h
    exact h
  · have h := hc.priceB
    rwa [Angle.mass_trans,rightShape_mass] at h
  obtain ⟨W,F,hf,hF⟩ := cut_mass hk ((leftShape_mass Q).trans_le hm)
  obtain ⟨V,G,hg,hG⟩ := cut_mass hk hm
  refine lt_of_le_of_lt (sum_le_sum ?_)
    (observed (F := F) (G := G) hK he hb hd hf hg hx hq hm hc ha.le)
  intro i hi
  split
  · rename_i h
    obtain ⟨v,hv⟩ := h
    rw [ite_eq_left (show ∃ w : L → ℝ,
      1/(K:ℝ)^2400*test P w < test (reduce F G Q) (tens (F.Bᵀ *ᵥ x i) (P *ᵥ w)) from
        ⟨v,lt_of_not_ge fun hn => hv (combine hk hq (hx.unit i hi) hc v
          (restore hK hF hG (hx.unit i hi) _ hn))⟩)]
  split <;> norm_num

end LogRank.CanopyFree
