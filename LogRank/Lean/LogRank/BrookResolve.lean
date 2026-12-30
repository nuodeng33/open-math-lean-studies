module

public import LogRank.BrookChartSlope
public import LogRank.BrookChainEval

/-! The inverse differential acts by a finite sequence of marked chains. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


def resolve (M : Matrix I (I × I) ℝ) (d : ℕ) (w : I → ℝ) (x y : I → R) :=
  ∑ n ∈ range (d+1), response (invChain M w n) x y

theorem response_strand (M : Matrix I (I × I) ℝ) (x : I → R) (n : ℕ) :
    response (chain M n) x x = strand M x n := by
  induction n with
  | zero => rw [response_chain_zero,strand_zero]
  | succ n ih => rw [response_chain_succ,ih,strand_succ]

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.word (hx : Deep P 1 x) (p : Tape I n) : ∏ i, x (p i) ∈ P ^ n := by
  have h : ∀ s : Finset (Fin n), ∏ i ∈ s, x (p i) ∈ P ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
      apply Ideal.mul_mem_mul _ ih
      simpa only [pow_one] using hx (p i)
  simpa only [card_univ,Fintype.card_fin] using h univ

theorem Deep.response_of (hx : Deep P 1 x) (T : BranchMap I n) (y : I → R) :
    Deep P n (response T x y) := by
  intro i
  refine (P^n).sum_mem fun j _ => (P^n).sum_mem fun p _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hx.word p))

theorem Deep.resolve_of (hy : Deep P 1 y) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w : I → ℝ) (x : I → R) : Deep P 1 (resolve M d w x y) := by
  apply Deep.sum
  intro n _ i
  refine (P^1).sum_mem fun j _ => (P^1).sum_mem fun p _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hy j))

theorem Responds.unique {w : I → ℝ} {u z : I → R}
    (h : Responds M d w u x y) (h' : Responds M d w u x z)
    (hp : P^(d+1) = ⊥) (hu : Deep P 1 u) : y = z := by
  have ha : ∀ n, Deep P n (y-z) := by
    intro n
    induction n with
    | zero => exact Deep.none _ _
    | succ n ih =>
      have he := (ih.fused (hu.series_pos M d) M).neg.tint_of w
      rw [show -(fuse M (y-z) (series M d u)) =
        fuse M z (series M d u) - fuse M y (series M d u) by rw [fuse_sub_left,neg_sub],
        tint_sub] at he
      have hb := Eq.trans h (Eq.symm h')
      rw [show y-z=tint w (fuse M z (series M d u))-tint w (fuse M y (series M d u)) by
        exact sub_eq_sub_iff_add_eq_add.mpr (hb.trans (add_comm _ _))]
      exact he
  exact sub_eq_zero.mp ((ha (d+1)).vanish hp (by omega))

end LogRank.Square.Fast.Brook
