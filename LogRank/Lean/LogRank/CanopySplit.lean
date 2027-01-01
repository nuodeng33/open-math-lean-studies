module

public import LogRank.CanopySplitMedium

/-! A low-dimensional alternative and a weighted alternative for each contraction. -/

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

theorem combine {a b : ℝ} (hb : 0 < b)
    (hq : Contractive Q) {u : H → ℝ} (hu : u ⬝ᵥ u ≤ 1)
    (hc : Decomp (rightShape Q)ᵀ a b A B P D) (v : L → ℝ)
    (hm : test Q (tens u (P *ᵥ v)) ≤ 1/b * test P v) :
    test Q (tens u v) ≤ 2*test A v + 4/b*test B v := by
  have h₁ : test Q (tens u (A *ᵥ v)) ≤ test A v := by
    apply (hq _).trans
    rw [tens_sq]
    exact mul_le_of_le_one_left (Angle.nn _) hu
  have h₂ : test Q (tens u (D *ᵥ v)) ≤ test (rightShape Q)ᵀ (D *ᵥ v) := by
    rw [section_test,← section_mass]
    exact Moment.test_mass _ hu
  have he : A *ᵥ v + (P *ᵥ v + D *ᵥ v) = v := by
    rw [← add_mulVec,← add_mulVec,hc.sum,one_mulVec]
  have h₃ := test_add Q u (A *ᵥ v) (P *ᵥ v + D *ᵥ v)
  rw [he] at h₃
  have h₄ := (test_add Q u (P *ᵥ v) (D *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm h₂) (by norm_num))
  apply h₃.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₄) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.lower v)
    (by positivity : 0 ≤ 4/b)))
  apply le_of_eq
  field_simp
  ring

theorem split (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : q+p+2400 ≤ e) (hH : Fintype.card H ≤ K^q) (hr : (K:ℝ)^4000 ≤ R)
    (hx : Canopy.ThinCloud K R U x) (hq : Contractive Q) (hm : mass Q ≤ (K:ℝ)^p) :
    ∃ A B : Matrix L L ℝ, Contractive A ∧ Contractive B ∧
      mass A ≤ mass Q * (K:ℝ)^4000 / R ∧ mass B ≤ mass Q * (K:ℝ)^2400 ∧
      (∑ i ∈ U, if ∃ v : L → ℝ,
        2*test A v + 4/(K:ℝ)^2400*test B v < test Q (tens (x i) v)
        then (1:ℝ) else 0) < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  have hk : 0 < K := hb.pos
  have ha : 0 < R / (K:ℝ)^4000 :=
    div_pos (lt_of_lt_of_le (by positivity) hr) (by positivity)
  have hu : 0 < (K:ℝ)^2400 := by positivity
  obtain ⟨A,B,P,D,hc⟩ := spectrum (rightShape Q)ᵀ ha hu
  refine ⟨A,B,hc.shortA,hc.shortB,?_,?_,?_⟩
  · have h := hc.priceA
    rw [mass_trans,rightShape_mass,div_div_eq_mul_div] at h
    exact h
  · have h := hc.priceB
    rwa [mass_trans,rightShape_mass] at h
  refine lt_of_le_of_lt (sum_le_sum ?_) (observed hK he hb hd hH hx hq hm hc ha.le)
  intro i hi
  split
  · rename_i h
    obtain ⟨v,hv⟩ := h
    rw [ite_eq_left (show ∃ w : L → ℝ,
      1/(K:ℝ)^2400*test P w < test Q (tens (x i) (P *ᵥ w)) from
        ⟨v,lt_of_not_ge fun hn => hv.not_ge (combine hu hq (hx.unit i hi) hc v hn)⟩)]
  split <;> norm_num

end LogRank.CanopySplit
