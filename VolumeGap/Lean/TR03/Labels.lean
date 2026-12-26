module

public import TR03.Pair
public import TR03.Signal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Distinct groups and groups used three or more times. The incidence
maps track their multiplicities including coordinates with no label. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {τ κ : Type*} [Fintype τ] [DecidableEq κ] (q : τ → Option κ)

def countAt (b : κ) := (univ.filter fun i => q i = some b).card

variable [Fintype κ]

def seen := univ.filter (fun b => 1 ≤ countAt q b)
def frequent := univ.filter (fun b => 3 ≤ countAt q b)

theorem visit {i : τ} {b : κ} (h : q i = some b) : b ∈ seen q :=
  mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩

theorem unfrequent (b : κ) (h : b ∉ frequent q) :
    (univ.filter fun i => q i = some b).card ≤ 2 := by
  by_contra! hh
  exact h (mem_filter.mpr ⟨mem_univ _,hh⟩)

theorem label_count : (seen q).card + 2*(frequent q).card ≤ Fintype.card τ := by
  have he (b : κ) : countAt q b = ∑ i : τ, if q i = some b then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have hu : ∑ b, countAt q b ≤ Fintype.card τ := by
    simp only [he]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : τ, (1:ℕ) := by
        refine sum_le_sum fun i _ => ?_
        cases h : q i with
        | none => simp
        | some d => simp
      _ = _ := by simp
  refine le_trans ?_ hu
  have ha (b : κ) : (if 1 ≤ countAt q b then (1:ℕ) else 0) +
      2 * (if 3 ≤ countAt q b then (1:ℕ) else 0) ≤ countAt q b := by
    split_ifs <;> omega
  have hv := sum_le_sum (s := univ) fun b _ => ha b
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id] at hv
  exact hv

omit [Fintype τ] in
theorem inc_row (S : Finset κ) (D : Matrix κ τ ℝ) (b : κ) (i : τ) :
    (inc S * (inc S)ᵀ * D) b i = if b ∈ S then D b i else 0 := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  have h : ∀ j : S, ((inc S)ᵀ * D) j i = D j.val i := by
    intro j
    simp [Matrix.mul_apply,inc,Function.swap,ite_mul]
  simp only [h]
  simp only [inc,of_apply,ite_mul,one_mul,zero_mul]
  exact (sum_finset_coe (fun j => if b = j then D j i else 0) S).trans
    (sum_ite_eq S b (fun j => D j i))

theorem clean_touched (a : ℝ) : inc (seen q) * (inc (seen q))ᵀ *
    (a • clean q (frequent q)) = a • clean q (frequent q) := by
  ext b i
  rw [inc_row]
  by_cases h : b ∈ seen q
  · exact ite_eq_left h
  have he : q i ≠ some b := fun hh => h (visit q hh)
  simp [clean,h,he]

theorem clean_extra {M : Matrix κ τ ℝ} {d : ℝ}
    (hm : ∀ b i, M b i = if q i = some b then d else 0) :
    ∃ R : Matrix (frequent q) τ ℝ, M = d • clean q (frequent q) + inc (frequent q) * R := by
  refine ⟨(inc (frequent q))ᵀ * M,?_⟩
  rw [← Matrix.mul_assoc]
  ext b i
  rw [Matrix.add_apply,inc_row,hm,Matrix.smul_apply,clean,of_apply,smul_eq_mul]
  by_cases h : b ∈ frequent q <;> by_cases he : q i = some b <;> simp [h,he]

end TR03
