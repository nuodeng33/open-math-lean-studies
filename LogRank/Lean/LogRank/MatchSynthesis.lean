module

public import LogRank.MatchWitness

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L J : Type} {g : ℕ}

def piece (v : H → ℝ) (w : L → ℝ) (B E : Matrix H L ℝ)
    (I S : Finset (Fin g)) : Tensor H L g :=
  fun z => ∏ i, if i ∈ S then B (z.1 i) (z.2 i) else idle v w E I i (z.1 i,z.2 i)

theorem sym_comb {ι : Type} (s : Finset ι) (c : ι → ℝ) (F : ι → Tensor H L g)
    (z : Words H L g) :
    sym (fun a => ∑ i ∈ s, c i * F i a) z = ∑ i ∈ s, c i * sym (F i) z := by
  simp only [sym, shuffle, av_sum, av_smul]

theorem sym_sum {ι : Type} (s : Finset ι) (F : ι → Tensor H L g)
    (z : Words H L g) :
    sym (fun a => ∑ i ∈ s, F i a) z = ∑ i ∈ s, sym (F i) z := by
  simp only [sym, shuffle, av_sum]

variable [Fintype J] [Fintype H] [Fintype L]
  {Q : Matrix J (H × L) ℝ} {c : J → ℝ} {B : Matrix H L ℝ}

omit [Fintype H] [Fintype L] in
theorem synthesize_slot (hq : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b))
    (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (I S : Finset (Fin g)) (i : Fin g) (a : H) (b : L)
    [Fintype (H × L)] :
    (∑ u : Letter H L J, source c v w E I S i u *
      (if i ∈ S then fire Q u (a,b) else pass u (a,b))) =
      if i ∈ S then B a b else idle v w E I i (a,b) := by
  classical
  rw [Fintype.sum_sum_type]
  by_cases hi : i ∈ S
  · simp [source, hi, fire, hq, mulVec, dotProduct, mul_comm]
  simp [source, hi, pass, mul_ite]

theorem synthesize_raw (hq : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b))
    (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ) (I S : Finset (Fin g))
    (z : Words H L g) :
    (∑ u, liftWord c v w E I S u * rawTest Q S u z) = piece v w B E I S z := by
  let f (i : Fin g) (u : Letter H L J) := source c v w E I S i u *
    (if i ∈ S then fire Q u (z.1 i,z.2 i) else pass u (z.1 i,z.2 i))
  simp only [liftWord, rawTest, ← prod_mul_distrib]
  rw [← Fintype.prod_sum f]
  exact prod_congr rfl fun i _ => synthesize_slot hq _ _ _ _ _ i _ _

theorem synthesize (hq : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b))
    (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ) (I : Finset (Fin g)) (p : ℕ)
    (z : Words H L g) :
    ((detector Q I p)ᵀ *ᵥ witness c v w E I p) z =
      ∑ S ∈ tests I p, sym (piece v w B E I S) z := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  trans ∑ S, if S ∈ tests I p then sym (piece v w B E I S) z else 0
  · refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ tests I p
    · simp only [detector, witness, transpose_apply, Matrix.of_apply, hS, ite_true]
      have heq := funext (synthesize_raw hq v w E I S)
      rw [← heq, sym_comb]
      exact sum_congr rfl fun u _ => mul_comm _ _
    simp [witness, hS]
  rw [sum_ite_mem, univ_inter]

end LogRank.Match
