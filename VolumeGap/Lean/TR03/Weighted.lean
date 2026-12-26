module

public import TR03.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A polynomial weighted sum that remains meaningful at singular spectra. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Sq ι} {C : Finset ι} {k m : ℕ}

/-- Weights absorb all inverses. This definition is continuous even if
several of the candidate blocks are singular. -/
def mixed (m : ℕ) (B : Sq ι) :=
  ∑ I ∈ powersetCard m univ, minor B I * ∑ i ∈ I, minor B (I.erase i)

theorem proj_extend (h : Projection P) (ht : P.trace = (C.card : ℝ) + 1) :
    ∑ i ∈ Cᶜ, minor P (insert i C) = minor P C := by
  by_cases hc : minor P C = 0
  · have hz (i : ι) : minor P (insert i C) = 0 :=
      singular_extension h.psd hc (subset_insert _ _)
    simp only [hz,sum_const_zero,hc]
  have hr : (contract P C).trace = 1 := by rw [contract_trace h hc,ht]; ring
  rw [← sum_attach Cᶜ]
  simp only [minor_one hc,← mul_sum,attach_eq_univ]
  change minor P C * (contract P C).trace = _
  rw [hr,mul_one]

theorem mixed_eq (h : Projection P) (ht : P.trace = (m : ℝ) + 1) :
    mixed (m+1) P = layer m P := by
  unfold mixed layer
  simp only [mul_sum]
  rw [sum_flags (fun C I => minor P I * minor P C)]
  refine sum_congr rfl fun I hI => ?_
  rw [← sum_mul,proj_extend h (by rw [(mem_powersetCard.mp hI).2,ht]),pow_two]

theorem projection_estimate (h : Projection P) (ht : P.trace = (m : ℝ) + 2)
    (hn : k + (m+2) = Fintype.card ι) :
    3 * mixed (m+2) P ≤ 2 * (k+2 : ℝ) * (m+2 : ℝ) * layer (m+2) P := by
  rw [mixed_eq (m := m+1) h (by rw [ht,Nat.cast_add,Nat.cast_one]; ring)]
  exact layer_ineq h ht hn

theorem bound_mixed (hp : P.PosDef) (c : ℝ) (hc : ∀ I : Pick ι m, c ≤ invTrace P I.val) :
    c * layer m P ≤ mixed m P := by
  rw [layer,mixed,mul_sum]
  refine sum_le_sum fun I hI => ?_
  have hu : c ≤ invTrace P I := hc ⟨I,(mem_powersetCard.mp hI).2⟩
  simp only [minor,← inverse_trace_det hp]
  have hh := mul_le_mul_of_nonneg_left hu (sq_nonneg (principal P I).det)
  linarith only [hh]

theorem layer_pos_of_sum {c : ℝ} (hc : 0 < c)
    (he : ∑ I ∈ powersetCard m univ, minor P I = c) : 0 < layer m P := by
  obtain ⟨I,hI,hn⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne hc.ne')
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨I,hI,sq_pos_of_ne_zero hn⟩

end TR03
