module

public import LogRank.CanopyFreeSelection

/-! The split uses no bound on any physical dimension, including the output dimension. -/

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

theorem split_sharp (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : p+2401 ≤ e) (hr : (K:ℝ)^4000 ≤ R)
    (hx : ThinCloud K R U x) (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ A B : Matrix L L ℝ, Contractive A ∧ Contractive B ∧
      Angle.mass A ≤ Angle.mass Q * (K:ℝ)^4000 / R ∧ Angle.mass B ≤ Angle.mass Q * (K:ℝ)^2400 ∧
      (∑ i ∈ U, if ∃ v : L → ℝ,
        2*test A v + 5/(K:ℝ)^2400*test B v < test Q (tens (x i) v)
        then (1:ℝ) else 0) < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  obtain ⟨A,B,hA,hB,ha,hb,_,hf⟩ := selected hK he hb hd hr hx hq hm
  refine ⟨A,B,hA,hB,ha,hb,lt_of_le_of_lt (sum_le_sum ?_) hf⟩
  intro i _
  split
  · rename_i h
    obtain ⟨v,hv⟩ := h
    rw [ite_eq_left (show Fault K x Q A B i from ⟨v,fun h => hv.not_ge h.high⟩)]
  split <;> norm_num

theorem loosen (h : 2*(p+2400) ≤ e) : p+2401 ≤ e :=
  (show p+2400+1 ≤ 2*(p+2400) by
    rw [two_mul]
    exact Nat.add_le_add_left ((by decide : 1 ≤ 2400).trans (Nat.le_add_left _ p)) _).trans h

theorem split (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : 2*(p+2400) ≤ e) (hr : (K:ℝ)^4000 ≤ R)
    (hx : ThinCloud K R U x) (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ A B : Matrix L L ℝ, Contractive A ∧ Contractive B ∧
      Angle.mass A ≤ Angle.mass Q * (K:ℝ)^4000 / R ∧ Angle.mass B ≤ Angle.mass Q * (K:ℝ)^2400 ∧
      (∑ i ∈ U, if ∃ v : L → ℝ,
        2*test A v + 8/(K:ℝ)^2400*test B v < test Q (tens (x i) v)
        then (1:ℝ) else 0) < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  obtain ⟨A,B,hA,hB,ha,hb',hf⟩ := split_sharp hK he hb (loosen hd) hr hx hq hm
  refine ⟨A,B,hA,hB,ha,hb',lt_of_le_of_lt (sum_le_sum ?_) hf⟩
  intro i _
  split
  · rename_i h
    obtain ⟨v,hv⟩ := h
    have hl : 5/(K:ℝ)^2400 * test B v ≤ 8/(K:ℝ)^2400 * test B v :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
        (test_nonneg B v)
    rw [ite_eq_left (show ∃ w, 2*test A w + 5/(K:ℝ)^2400 * test B w < test Q (tens (x i) w) from
      ⟨v,lt_of_le_of_lt (add_le_add le_rfl hl) hv⟩)]
  split <;> norm_num

end LogRank.CanopyFree
