import FolioRows

namespace Folio
open Finset

theorem pair_kernel {A B : Row} {R : ℚ} (ha : A.good) (hb : B.good)
    (hr : (rem A B R).good) : Whole (A.x*B.y*R) := by
  let b := fun a => (block A B R a).charge
  let P := fun a => (block A B R a).coeff
  have h : ∀ a ∈ rows, valid two (b a) (P a) := by
    intro a _
    apply two_good
    cases a with
    | none => exact hr
    | some i => cases i; exact ha; exact hb
  have g : ∀ a ∈ rows, isolated (P a) (slots two some a) (two \ slots two some a) := by
    intro a _
    cases a with
    | none =>
      rw [no_slots]
      exact residual_out A B R
    | some i =>
      rw [allocated]
      exact singleton_out _ i
  have e := no_compensation b P (fun j _ => all_rows (some j))
    (fun j _ => no_charge A B R j) h g
  simpa [read,rows,P,block,allocated,no_slots,Row.coeff,rem,mul_assoc] using e

theorem cross_answer {I : Type*} (U : Finset I) (A B : I → Row) (R : I → ℚ)
    (h : ∀ i ∈ U, (A i).good ∧ (B i).good ∧ (rem (A i) (B i) (R i)).good)
    (s : ℤ) (hs : 2 ≤ s) :
    (∑ i ∈ U, (A i).x*(B i).y*R i) ≠ (s:ℚ)⁻¹ := by
  have q : Whole (∑ i ∈ U, (A i).x*(B i).y*R i) := by
    apply w_sum
    intro i hi
    obtain ⟨a,b,c⟩ := h i hi
    exact pair_kernel a b c
  intro eq
  rw [eq] at q
  have a : (1:ℚ) < s := by
    simpa using (Int.cast_lt.mpr (show (1:ℤ)<s by omega) : ((1:ℤ):ℚ)<s)
  have p : (0:ℚ) < s := lt_trans zero_lt_one a
  have c : (1:ℚ) ≤ (s:ℚ)⁻¹ := smallest zero_lt_one (by rwa [div_one]) (inv_pos.mpr p)
  rw [←one_div,one_le_div p] at c
  exact (not_lt_of_ge c) a

end Folio
