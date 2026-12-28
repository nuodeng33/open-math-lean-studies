import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite sign tests. No cohomology or algebraicity is assumed by
the Parseval identity. The geometry supplying a particular coefficient
system is treated separately in the notes. -/
noncomputable section
open Finset
open scoped Classical
namespace SignEnergy

variable {ι κ : Type}

def character (A : Finset ι) (s : ι → Bool) : ℝ :=
  ∏ i ∈ A, if s i then (-1:ℝ) else 1

def togg (i : ι) (s : ι → Bool) : ι → Bool := fun j => if j = i then !(s j) else s j

theorem toggle_twice (i : ι) (s : ι → Bool) : togg i (togg i s) = s := by
  funext j
  by_cases h : j = i <;> simp [togg,h]

theorem toggle_value (i : ι) (s : ι → Bool) (A : Finset ι) :
    character A (togg i s) = (if i ∈ A then -1 else 1) * character A s := by
  have same (B : Finset ι) (h : i ∉ B) : character B (togg i s) = character B s := by
    unfold character
    apply prod_congr rfl
    intro j hj
    have hn : j ≠ i := by rintro rfl; exact h hj
    simp [togg,hn]
  by_cases h : i ∈ A
  · rw [ite_eq_left h]
    have hw := same (A.erase i) (notMem_erase i A)
    unfold character at *
    rw [← prod_erase_mul _ _ h, ← prod_erase_mul A _ h, hw]
    cases hk : s i <;> simp [togg,hk]
  · rw [ite_eq_right h,one_mul,same _ h]

theorem square_one (A : Finset ι) (s : ι → Bool) :
    character A s * character A s = 1 := by
  unfold character
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  split <;> norm_num

variable [Fintype ι] [Fintype κ]

theorem orthogonal {A B : Finset ι} (h : A ≠ B) :
    ∑ s : ι → Bool, character A s * character B s = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (fun hx : ∀ j, j ∈ A ↔ j ∈ B => Finset.ext hx) h)
  apply sum_involution (fun s _ => togg i s)
  · intro s _
    rw [toggle_value,toggle_value]
    by_cases ha : i ∈ A
    · have hb : i ∉ B := fun hb => hi (iff_of_true ha hb)
      simp [ha,hb]
    · have hb : i ∈ B := by by_contra hh; exact hi (iff_of_false ha hh)
      simp [ha,hb]
  · intro s _ _ he
    have hx := congrFun he i
    cases hh : s i <;> simp [togg,hh] at hx
  · intro s _
    exact mem_univ _
  · intro s _
    exact toggle_twice i s

def evaluate (c : Finset ι → ℝ) (s : ι → Bool) : ℝ :=
  ∑ A, c A * character A s

theorem parseval (c : Finset ι → ℝ) :
    ∑ s, evaluate c s ^ 2 = (Fintype.card (ι → Bool) : ℝ) * ∑ A, c A ^ 2 := by
  unfold evaluate
  simp only [sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  rw [sum_eq_single A]
  · simp only [mul_mul_mul_comm (c A) _ (c A), square_one, mul_one, sum_const,
      card_univ, nsmul_eq_mul]
  · intro B _ h
    simp only [mul_mul_mul_comm (c A) _ (c B), ← mul_sum, orthogonal (Ne.symm h), mul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem support_ball (D : ℝ) (u : κ → ℝ)
    (h : ∀ y : κ → ℝ, (∑ j, y j ^ 2) ≤ 1 → 0 ≤ D + ∑ j, u j * y j) :
    (∑ j, u j ^ 2) ≤ D^2 := by
  let S := ∑ j, u j ^ 2
  by_cases hs : S ≤ 0
  · exact hs.trans (sq_nonneg _)
  have hp : 0 < S := lt_of_not_ge hs
  have hn : 0 < Real.sqrt S := Real.sqrt_pos.mpr hp
  have he : (∑ j, (-u j / Real.sqrt S)^2) = 1 := by
    simp only [div_pow, neg_sq, ← sum_div, Real.sq_sqrt hp.le]
    exact div_self hp.ne'
  have hb : (∑ j, u j * (-u j / Real.sqrt S)) = -Real.sqrt S := by
    simp only [← mul_div_assoc, mul_neg, ← sq, ← sum_div, sum_neg_distrib]
    change -S / Real.sqrt S = _
    rw [div_eq_iff hn.ne', neg_mul, ← sq, Real.sq_sqrt hp.le]
  have hd := h (fun j => -u j / Real.sqrt S) he.le
  rw [hb] at hd
  change S ≤ _
  nlinarith [Real.sq_sqrt hp.le]

def Tests (c : Finset ι → ℝ) (v : κ → Finset ι → ℝ) : Prop :=
  ∀ (s : ι → Bool) (y : κ → ℝ), (∑ j, y j ^ 2) ≤ 1 →
    0 ≤ evaluate c s + ∑ j, evaluate (v j) s * y j

theorem energy {c : Finset ι → ℝ} {v : κ → Finset ι → ℝ} (h : Tests c v) :
    (∑ j, ∑ A, v j A ^ 2) ≤ ∑ A, c A ^ 2 := by
  have hp : (0:ℝ) < Fintype.card (ι → Bool) := by
    exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [← parseval, mul_sum]
  simp_rw [← parseval (v _)]
  rw [sum_comm]
  exact sum_le_sum fun s _ => support_ball _ _ (h s)

end SignEnergy
