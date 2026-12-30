module

public import LogRank.ArcMarkWick
public import LogRank.FastInvAverage

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {N k h : ℕ}

theorem sqMean_prod (F : (I ⊕ J → ℂ) → ℂ) :
    sqMean N F = ∑ x : Nodes I N, prob x *
      sqMean N (fun y : J → ℂ => F (Sum.elim (coord x) y)) := by
  let : DecidableEq (I ⊕ J) := fun a b => Classical.propDecidable (a = b)
  let e : Nodes I N × Nodes J N ≃ Nodes (I ⊕ J) N :=
    (Equiv.sumArrowEquivProdArrow I J (Node N)).symm
  rw [sqMean]
  trans ∑ p : Nodes I N × Nodes J N, prob (e p) * Complex.normSq (F (coord (e p)))
  · exact Fintype.sum_equiv e.symm _ _ fun u => by rw [e.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sqMean,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : coord (e (x,y)) = Sum.elim (coord x) (coord y) := by
    funext j
    cases j <;> rfl
  rw [he,prob,Fintype.prod_sum_type,mul_assoc]
  rfl

theorem sqMean_left (F : (I → ℂ) → ℂ) :
    sqMean N (fun g : I ⊕ J → ℂ => F (g ∘ Sum.inl)) = sqMean N F := by
  rw [sqMean_prod,sqMean]
  refine sum_congr rfl fun x _ => ?_
  have he (y : J → ℂ) : (Sum.elim (coord x) y ∘ Sum.inl) = coord x := rfl
  simp only [he,sqMean,← sum_mul,prob_total,one_mul]

theorem coefficient_fourth (hh : h ≤ k) (hk : k ≤ N)
    (T : (j : ℕ) → Tape I j → ℂ)
    (ht : ∀ j x (σ : Perm (Fin j)), T j (x ∘ σ) = T j x) :
    ((h.factorial:ℝ) * ∑ x, Complex.normSq (T h x)) ^ 2 ≤
      sqMean N (fun g => (∑ j ∈ range (k+1), cpoly (T j) g) *
        ∑ j ∈ range (k+1), cpoly (T j) g) := by
  apply le_trans _ (sqMean_fourth (fun g => ∑ j ∈ range (k+1), cpoly (T j) g))
  rw [cpoly_all hk T ht]
  have hnn (i : ℕ) := sum_nonneg (s := univ) fun x _ => Complex.normSq_nonneg (T i x)
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (hnn h))
    (single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg i.factorial) (hnn i))
      (mem_range.mpr (Nat.lt_succ_of_le hh))) _

end LogRank.Square.Fast.Arc
