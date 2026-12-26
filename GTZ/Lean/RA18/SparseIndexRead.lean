module

public import RA18.SparseIndexChoice
public import RA18.JointPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read a tight witness in the two coordinate systems used in
the exchange chart. This needs no differentiability of eigenvalues. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

namespace Chart

variable (Q : Chart ι r)

abbrev tests := ↥(tightSets Q.A Q.w)

omit [DecidableEq ι] in
theorem contact_orthogonal (S : Q.tests) {x : Fin r → ℝ} (hx : gap Q.A Q.w S.val x = 0)
    (y : Fin r → ℝ) :
    ∑ a, Joint.select S.val Q.w a * (Q.A *ᵥ x) a * (Q.A *ᵥ y) a = 0 := by
  have hh := gap_translate (fun z => sub_nonneg.mpr ((mem_tight.mp S.property).2 z)) hx y 1
  rw [one_smul] at hh
  have he : 2 * (∑ a, Joint.select S.val Q.w a * (Q.A *ᵥ x) a * (Q.A *ᵥ y) a) =
      gap Q.A Q.w S.val (y+x) - gap Q.A Q.w S.val y - gap Q.A Q.w S.val x := by
    simp only [Joint.gap_as_sum,mulVec_add,Pi.add_apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  linarith only [he,hx,hh]

def tail (S : Q.tests) (x : Fin r → ℝ) (j : Q.J) :=
  Joint.select S.val Q.w j.val * (Q.A *ᵥ x) j.val / Real.sqrt (1-Q.e j)

theorem tail_read (S : Q.tests) {x : Fin r → ℝ} (hx : gap Q.A Q.w S.val x = 0)
    (i : Fin r) :
    (Q.T *ᵥ Q.tail S x) i =
      -(Joint.select S.val Q.w (Q.lead i) * (Q.A *ᵥ x) (Q.lead i)) / Real.sqrt (Q.d i) := by
  let y : Fin r → ℝ := Pi.single i 1
  have he := Q.contact_orthogonal S hx y
  rw [← Positive.budget_sum _ Q.lead] at he
  have hval (k) : (Q.A *ᵥ y) (Q.lead k) = y k / Real.sqrt (Q.d k) := by
    apply (eq_div_iff (Real.sqrt_pos.mpr (Q.d_pos k)).ne').mpr
    rw [mul_comm]
    exact Q.scaled y k
  have hh : (Q.T *ᵥ Q.tail S x) i =
      ∑ j : Q.J, Joint.select S.val Q.w j.val * (Q.A *ᵥ x) j.val * (Q.A *ᵥ y) j.val := by
    refine sum_congr rfl fun j _ => ?_
    have hp := Real.sqrt_pos.mpr (sub_pos.mpr (Q.e_lt j))
    rw [show (Q.A *ᵥ y) j.val = Q.A j.val i from congrFun (mulVec_single_one Q.A i) j.val]
    change Real.sqrt (1-Q.e j) * Q.A j.val i * Q.tail S x j = _
    unfold tail
    field_simp
  rw [hh]
  simp_rw [hval] at he
  simp only [y,Pi.single_apply,ite_div,zero_div,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true] at he
  unfold y
  simp only [div_eq_mul_inv,one_mul] at he ⊢
  linarith only [he]

theorem tail_external (S : Q.tests) {x : Fin r → ℝ}
    (hf : ∀ j : Q.J, j.val ∉ S.val → (Q.A *ᵥ x) j.val = 0) :
    Q.tail S x = Q.Tᵀ *ᵥ x := by
  funext j
  rw [Q.outside_eval,tail]
  by_cases hj : j.val ∈ S.val
  · have hp := sub_pos.mpr (Q.e_lt j)
    have he : Joint.select S.val Q.w j.val = 1-Q.e j := by simp [Joint.select,hj,e]
    rw [he,div_eq_iff (Real.sqrt_pos.mpr hp).ne']
    calc
      _ = (Real.sqrt (1-Q.e j))^2 * (Q.A *ᵥ x) j.val :=
        by rw [Real.sq_sqrt hp.le]
      _ = _ := by ring
  rw [hf j hj,mul_zero,zero_div,mul_zero]

end Chart
end RA18.Weight.Index
