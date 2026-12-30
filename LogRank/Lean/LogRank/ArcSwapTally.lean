module

public import LogRank.ArcSwapArray

/-! One unresolved mark is either replaced by a single finished mark
or split into two unresolved ones. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {M : Rect Z d U} {Q : Rect Z d V}

def binary (M : Rect Z d U) : Rect Z d (U × U) := (cut Z d)ᵀ * kronecker M M

def Step (M : Rect Z d U) (Q : Rect Z d V) (u : ℝ) : Prop :=
  ∃ (R : Matrix U V ℝ) (W : Matrix U (U × U) ℝ),
    Cost R 1 ∧ Cost W (16*u^2) ∧ M = Q*Rᵀ + binary M*Wᵀ

theorem tally_left (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ) :
    tally M Q f (n+1) m =
      ∑ x : Tape U n, ∑ y : Tape V m, en (testSlot M f (tail M Q x y)) := by
  rw [tally,Match.sum_cons,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [en_sum,testSlot,tail,chain_step,Match.cons_zero,Match.cons_succ,mix_assoc]

theorem tally_right (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ) :
    tally M Q f n (m+1) =
      ∑ x : Tape U n, ∑ y : Tape V m, en (testSlot Q f (tail M Q x y)) := by
  rw [tally]
  refine sum_congr rfl fun x _ => ?_
  rw [Match.sum_cons,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [en_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [testSlot,tail,chain_step,Match.cons_zero,Match.cons_succ]
  rw [← mix_assoc,mix_comm _ (Q.col j),mix_assoc]

theorem tally_double (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ) :
    tally M Q f (n+2) m =
      ∑ x : Tape U n, ∑ y : Tape V m, en (testSlot (binary M) f (tail M Q x y)) := by
  rw [tally_left,Match.sum_cons,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [en_sum,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [en_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [testSlot,tail,chain_step,Match.cons_zero,Match.cons_succ,mix_assoc]
  rw [← mix_assoc (M.col j) (M.col i)]
  rfl

private theorem step_en (he : Step M Q u) (f z : Coef Z d) :
    en (testSlot M f z) ≤ 2*(en (testSlot Q f z) + (16*u^2)*en (testSlot (binary M) f z)) := by
  obtain ⟨R,W,hR,hW,hM⟩ := he
  have ht : testSlot M f z =
      R *ᵥ testSlot Q f z + W *ᵥ testSlot (binary M) f z := by
    rw [testSlot_eq,testSlot_eq,testSlot_eq]
    conv_lhs => rw [hM,transpose_add,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,add_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  rw [ht]
  apply (en_add _ _).trans
  exact mul_le_mul_of_nonneg_left (add_le_add ((hR _).trans_eq (one_mul _)) (hW _))
    (by norm_num)

theorem tally_step (he : Step M Q u) (f : Coef Z d) (n m : ℕ) :
    tally M Q f (n+1) m ≤ 2*(tally M Q f n (m+1) + (16*u^2)*tally M Q f (n+2) m) := by
  rw [tally_left,tally_right,tally_double]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => step_en he f _

end LogRank.Square.Fast.Arc.Swap
