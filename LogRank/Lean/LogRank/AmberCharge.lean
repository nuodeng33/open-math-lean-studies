module

public import LogRank.AmberSplit

/-! Each old coefficient can occur once for each insertion position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

variable [Fintype Z] [Fintype I]
open scoped Classical in
theorem charge (x : Coef (Z ⊕ I) d) (f : I → Key Z d → ℝ)
    (hf : ∀ i b, 0 ≤ f i b)
    (h₀ : ∀ a, (∀ i, labels a ≠ [i]) → x a = 0)
    (h₁ : ∀ a i, labels a = [i] → (x a)^2 ≤ f i (strip a)) :
    en x ≤ ((d:ℝ)+1)*(∑ i, ∑ b, f i b) := by
  let A := Fin (d+1) × I × Key Z d
  let c (u : A) (a : Key (Z ⊕ I) d) :=
    if build u.1 u.2.1 u.2.2 = a then f u.2.1 u.2.2 else 0
  have hc (u : A) (a : Key (Z ⊕ I) d) : 0 ≤ c u a := by
    unfold c
    split
    · exact hf _ _
    exact le_rfl
  have hm (a : Key (Z ⊕ I) d) : (x a)^2 ≤ ∑ u : A, c u a := by
    by_cases h : ∃ i, labels a = [i]
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,hj⟩ := restore a hi
      apply le_trans _ (single_le_sum (s := univ) (f := fun u => c u a)
        (fun u _ => hc u a) (mem_univ (j,i,strip a)))
      simpa only [c,hj,↓reduceIte] using h₁ a i hi
    rw [h₀ a (not_exists.mp h),zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun u _ => hc u a
  rw [en_sum]
  apply (sum_le_sum (fun a _ => hm a)).trans_eq
  rw [sum_comm]
  simp only [c,sum_ite_eq,mem_univ,↓reduceIte,A,Fintype.sum_prod_type]
  simp [nsmul_eq_mul]

end LogRank.Amber
