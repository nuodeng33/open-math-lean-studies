module

public import LogRank.BrookPolyDiff

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem within_poly (U : Tape I n → ℝ) : Within n (poly U) :=
  .form le_rfl ⟨_,rfl⟩

theorem poly_empty (U : Tape I 0 → ℝ) :
    poly U = fun _ => (U default : ℂ) := by
  funext g
  simp [poly,mono]

omit [Fintype I] in
theorem inv_first_two {U : Tape I (n+2) → ℝ} (hu : Invariant U)
    (i j : I) (x : Tape I n) :
    U (Match.cons i (Match.cons j x)) = U (Match.cons j (Match.cons i x)) := by
  have he : Match.cons j (Match.cons i x) ∘ Equiv.swap 0 (Fin.succ 0) =
      Match.cons i (Match.cons j x) := by
    funext a
    cases a using Fin.cases with
    | zero => simp only [Function.comp_apply,Equiv.swap_apply_left,Match.cons_succ,Match.cons_zero]
    | succ a =>
      cases a using Fin.cases with
      | zero =>
        simp only [Function.comp_apply,Equiv.swap_apply_right,Match.cons_succ,Match.cons_zero]
      | succ a =>
        simp only [Function.comp_apply,Equiv.swap_apply_def,Fin.succ_ne_zero,
          Fin.succ_inj,ite_false,Match.cons_succ]
  exact (congrArg U he.symm).trans (hu _ _)

theorem part_poly_first (i : I) (U : Tape I (n+1) → ℝ) :
    part i (poly U) = poly (fun x => U (Match.cons i x)) +
      ∑ j, variableAt j * part i (poly (fun x => U (Match.cons j x))) := by
  let V (j : I) := poly (fun x => U (Match.cons j x))
  have hv (j : I) : Within n (V j) := within_poly _
  have h (j : I) := (Within.var j).mul (hv j)
  have he : poly U = ∑ j, variableAt j * V j := by
    funext g
    rw [poly_cons,Finset.sum_apply]
    rfl
  rw [he,part_sum i _ (fun j _ => h j)]
  have ht (j : I) := part_mul i (Within.var j) (hv j)
  simp only [ht,part_variableAt,ite_mul,one_mul,zero_mul,
    sum_add_distrib,Fintype.sum_ite_eq]
  rfl


theorem part_poly (i : I) {U : Tape I (n+1) → ℝ} (hu : Invariant U) :
    part i (poly U) = ((n:ℂ)+1) • poly (fun y => U (Match.cons i y)) := by
  induction n with
  | zero =>
    rw [part_poly_first]
    simp only [poly_empty,part_const,mul_zero,sum_const_zero,add_zero,
      Nat.cast_zero,zero_add,one_smul]
  | succ n ih =>
    rw [part_poly_first]
    have he (j : I) :
        part i (poly (fun y => U (Match.cons j y))) =
          ((n:ℂ)+1) • poly (fun y => U (Match.cons i (Match.cons j y))) := by
      rw [ih (inv_cons hu j)]
      exact congrArg (fun V => ((n:ℂ)+1) • poly V) (funext (inv_first_two hu j i))
    funext g
    simp only [he,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Finset.sum_apply,variableAt,
      smul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [poly_cons]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

end LogRank.Square.Fast.Brook
