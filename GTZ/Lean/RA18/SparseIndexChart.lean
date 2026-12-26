module

public import RA18.SparsePositiveSelection
public import RA18.SparseIndexSigns
public import RA18.UnitRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Weighted coordinates of a tight basis and its exterior block. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

structure Chart (ι : Type) [Fintype ι] (r : ℕ) where
  A : Matrix ι (Fin r) ℝ
  w : ι → ℝ
  I : Finset ι
  lead : Fin r ≃ I
  hm : Minimum A w
  budget : ∑ i, w i < 1
  tight : Wins A w I
  scaled : ∀ x i, Real.sqrt (w (lead i)) * (A *ᵥ x) (lead i) = x i

namespace Chart
variable (Q : Chart ι r)

abbrev J := (Q.Iᶜ : Finset ι)
def d (i : Fin r) := Q.w (Q.lead i)
def e (j : ↥Q.J) := Q.w j.val
def T : Matrix (Fin r) Q.J ℝ :=
  Matrix.of fun i j => Real.sqrt (1-Q.e j) * Q.A j.val i

omit [DecidableEq ι] in
theorem card : Q.I.card = r := (Fintype.card_coe Q.I).symm.trans
  ((Fintype.card_congr Q.lead).symm.trans (Fintype.card_fin r))

omit [DecidableEq ι] in
theorem d_pos (i : Fin r) : 0 < Q.d i := Q.hm.pos _

theorem e_pos (j : ↥Q.J) : 0 < Q.e j := Q.hm.pos _

omit [DecidableEq ι] in
theorem d_lt (i : Fin r) : Q.d i < 1 := below_one Q.hm.pos Q.budget _

theorem e_lt (j : ↥Q.J) : Q.e j < 1 := below_one Q.hm.pos Q.budget _

theorem total : (∑ i, Q.d i) + ∑ j, Q.e j < 1 :=
  (Positive.budget_sum Q.w Q.lead).trans_lt Q.budget

theorem outside_eval (x : Fin r → ℝ) (j : ↥Q.J) :
    (Q.Tᵀ *ᵥ x) j = Real.sqrt (1-Q.e j) * (Q.A *ᵥ x) j.val := by
  simp only [T,mulVec,dotProduct,transpose_apply,of_apply,mul_sum,mul_assoc]

omit [DecidableEq ι] in
theorem scaled_sq (x : Fin r → ℝ) (i : Fin r) :
    Q.d i * ((Q.A *ᵥ x) (Q.lead i))^2 = (x i)^2 := by
  rw [← Real.sq_sqrt (Q.d_pos i).le,← mul_pow]
  exact congrArg (fun z : ℝ => z^2) (Q.scaled x i)

theorem outside_form (x : Fin r → ℝ) :
    gap Q.A Q.w Q.J x = sq (Q.Tᵀ *ᵥ x) - sq x := by
  have hc : cost Q.A Q.w x = sq x + ∑ j : Q.J, Q.e j * ((Q.A *ᵥ x) j.val)^2 := by
    rw [cost,← Positive.budget_sum (fun a => Q.w a * ((Q.A *ᵥ x) a)^2) Q.lead]
    exact congrArg (fun z => z + ∑ j : Q.J, Q.e j * ((Q.A *ᵥ x) j.val)^2)
      (sum_congr rfl fun i _ => Q.scaled_sq x i)
  have he (j : Q.J) : ((Q.Tᵀ *ᵥ x) j)^2 =
      ((Q.A *ᵥ x) j.val)^2 - Q.e j * ((Q.A *ᵥ x) j.val)^2 := by
    rw [Q.outside_eval,mul_pow,Real.sq_sqrt (sub_pos.mpr (Q.e_lt j)).le,sub_mul,one_mul]
  rw [gap,hc,show sq (Q.Tᵀ *ᵥ x) = _ from sum_congr rfl (fun j _ => he j),sum_sub_distrib]
  rw [show (∑ j : Q.J, ((Q.A *ᵥ x) j.val)^2) =
    ∑ j ∈ Q.J, ((Q.A *ᵥ x) j)^2 from sum_attach Q.J (fun j => ((Q.A *ᵥ x) j)^2)]
  ring

theorem grows : ∃ x, sq x < sq (Q.Tᵀ *ᵥ x) := by
  obtain ⟨x,hx,hg⟩ := Q.hm.lost Q.I Q.card
  refine ⟨x,sub_pos.mp ?_⟩
  rw [← Q.outside_form]
  by_contra! h
  have hc (i : ι) : ((Q.A *ᵥ x) i)^2 ≤ cost Q.A Q.w x := by
    by_cases hi : i ∈ Q.I
    · exact (single_le_sum (f := fun a => ((Q.A *ᵥ x) a)^2)
        (fun a _ => sq_nonneg _) hi).trans (sub_nonpos.mp hg)
    exact (single_le_sum (f := fun a => ((Q.A *ᵥ x) a)^2)
      (fun a _ => sq_nonneg _) (show i ∈ Q.J from mem_compl.mpr hi)).trans (sub_nonpos.mp h)
  have ht : cost Q.A Q.w x ≤ (∑ i, Q.w i) * cost Q.A Q.w x := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (Q.hm.pos i).le
  exact (mul_lt_of_lt_one_left (cost_pos Q.hm.full Q.hm.pos hx) Q.budget).not_ge ht

end Chart
end RA18.Weight.Index
