module

public import LogRank.BrookChainBase
public import LogRank.BrookBilinear

/-! The distinguished slot remains linear under composition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}


omit [Fintype L] in
theorem putRight_apply (M : Matrix I (I × J) ℝ) (C : Matrix J L ℝ)
    (o i : I) (l : L) :
    putRight M C o (i,l) = ∑ j, M o (i,j) * C j l := by
  simp [putRight, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

omit [Fintype J] [Fintype T] in
theorem graft_apply (e : J × L ≃ T) (A : Matrix I (I × J) ℝ)
    (B : Matrix I (I × L) ℝ) (o i : I) (j : J) (l : L) :
    graft e A B o (i,e (j,l)) = ∑ u, B o (u,l) * A u (i,j) := by
  change (B * kronecker A (1 : Matrix L L ℝ)) o ((i,(e.symm (e (j,l))).1),
    (e.symm (e (j,l))).2) = _
  rw [e.symm_apply_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

variable {R : Type} [CommRing R] [Algebra ℝ R]

omit [Fintype I] [Algebra ℝ R] in
theorem joinTape_prod (e : m+n = h) (x : I → R) (a : Tape I m) (b : Tape I n) :
    (∏ j, x (joinTape I e (a,b) j)) = (∏ j, x (a j)) * (∏ j, x (b j)) := by
  let f : Fin m ⊕ Fin n ≃ Fin h := finSumFinEquiv.trans (finCongr e)
  change (∏ j, x (blend f (a,b) j)) = _
  rw [← f.prod_comp (fun j => x (blend f (a,b) j)), Fintype.prod_sum_type]
  simp only [blend_left, blend_right]

omit [Fintype I] [Algebra ℝ R] in
theorem prependSlot_prod (x : I → R) (i : I) (a : Tape I n) :
    (∏ j, x (prependSlot I n (i,a) j)) = x i * ∏ j, x (a j) := by
  rw [Fin.prod_univ_succ]
  simp [prependSlot, Match.cons_zero, Match.cons_succ]

theorem response_graft (e : m+n = h) (A : BranchMap I m) (B : BranchMap I n)
    (x y : I → R) :
    response (graft (joinTape I e) A B) x y = response B x (response A x y) := by
  funext o
  have hl (i : I) :=
    (joinTape I e).sum_comp (fun t => graft (joinTape I e) A B o (i,t) •
      (y i * ∏ j, x (t j)))
  unfold response
  simp_rw [← hl]
  simp only [Fintype.sum_prod_type, graft_apply, joinTape_prod,
    Finset.sum_smul, mul_smul, sum_mul, smul_mul_assoc, smul_sum, mul_assoc]
  have swap (F : I → Tape I m → Tape I n → I → R) :
      (∑ i, ∑ a, ∑ b, ∑ j, F i a b j) = ∑ j, ∑ b, ∑ i, ∑ a, F i a b j := by
    simp_rw [show ∀ i a, (∑ b, ∑ j, F i a b j) = ∑ j, ∑ b, F i a b j from
      fun _ _ => sum_comm]
    have hi : (∑ p : I × Tape I m, ∑ q : I × Tape I n, F p.1 p.2 q.2 q.1) =
        ∑ q : I × Tape I n, ∑ p : I × Tape I m, F p.1 p.2 q.2 q.1 := sum_comm
    simpa only [Fintype.sum_prod_type] using hi
  exact swap _

end LogRank.Square.Fast.Brook
