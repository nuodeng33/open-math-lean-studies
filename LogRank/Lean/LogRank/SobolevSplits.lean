module

public import LogRank.SobolevWeight

/-! A prefix length or a suffix length identifies a split of
a fixed word. Either coordinate can pay for the full row sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}


def splits (a : Key Z d) :=
  (univ : Finset (Duo Z d)).filter fun p => a.val = p.1.val ++ p.2.val

private theorem count (a : Key Z d) (n : Duo Z d → ℕ)
    (hi : Set.InjOn n (splits a : Set (Duo Z d))) (hn : ∀ p, n p ≤ d) :
    ∑ p ∈ splits a, tail (n p) ≤ 2 := by
  rw [← sum_image hi]
  have hs : (splits a).image n ⊆ range (d+1) := by
    intro i ht
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (hn p))
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold tail;positivity)).trans
    ((tail_sum _).trans (sub_le_self _ (by positivity)))

theorem ratio_row (a : Key Z d) :
    ∑ p ∈ splits a, ratio p.1.val.length p.2.val.length ≤ 8 := by
  have hl : ∑ p ∈ splits a, tail p.1.val.length ≤ 2 := by
    refine count a (fun p => p.1.val.length) ?_ (fun p => p.1.property)
    intro i hi j hj he
    have hp := List.append_inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2) he
    exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)
  have hr : ∑ p ∈ splits a, tail p.2.val.length ≤ 2 := by
    refine count a (fun p => p.2.val.length) ?_ (fun p => p.2.property)
    intro i hi j hj he
    have hv := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    have hx := congrArg List.length hv
    rw [List.length_append,List.length_append] at hx
    change i.2.val.length = j.2.val.length at he
    have hp := List.append_inj hv (by omega)
    exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)
  apply (sum_le_sum (s := splits a) fun p _ =>
    ratio_tail p.1.val.length p.2.val.length).trans
  rw [← Finset.mul_sum,sum_add_distrib]
  linarith only [hl,hr]

end LogRank.Square.Fast.Sobolev
