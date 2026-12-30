module

public import LogRank.DoubleMarkSlots

/-! Every ordered choice of the two lists of marked slots contributes
the same sum over free permutations. All other pairings are nonnegative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {h k s N : ℕ}

private theorem sum_bound (e : Fin h ⊕ Fin s ≃ Fin k) (q : Perm (Fin (k+k)) → ℝ)
    (hp : ∀ σ, 0 ≤ q σ)
    (hc : ∀ p σ, q (encode e (p,σ)) = q (onTail (cross e) σ)) :
    (k.descFactorial h : ℝ)^2 * (∑ σ : Perm (Fin (s+s)), q (onTail (cross e) σ)) ≤
      ∑ σ, q σ := by
  have hl : (∑ p, q (encode e p)) ≤ ∑ σ, q σ := by
    rw [← sum_image (f := q) (encode_inj e).injOn]
    exact sum_le_univ_sum_of_nonneg hp
  rw [Fintype.sum_prod_type] at hl
  simpa only [hc,sum_const,card_univ,nsmul_eq_mul,Choices,Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_fin,Nat.cast_mul,sq] using hl

private theorem sub_perms (hn : k+k ≤ N) (hm : s+s ≤ N)
    (e : Fin h ⊕ Fin s ≃ Fin k) {U : Tape I k → ℝ} (hu : Invariant U) :
    let F := place U finSumFinEquiv
    (k.descFactorial h : ℝ)^2 *
      (∑ x : Fin h ⊕ Fin h → I, sqMean N (poly (fun y => F (blend (cross e) (x,y))))) ≤
        sqMean N (poly F) := by
  intro F
  let q := fun σ : Perm (Fin (k+k)) => F ⬝ᵥ (fun y => F (y ∘ σ))
  have hp (σ) : 0 ≤ q σ := place_pair hu finSumFinEquiv (finSumFinEquiv.trans σ)
  have hc (p : Choices h k) (σ : Perm (Fin (s+s))) :
      q (encode e (p,σ)) = q (onTail (cross e) σ) := by
    exact congrArg (fun v => F ⬝ᵥ v)
      (funext fun y => move_place e p hu (y ∘ onTail (cross e) σ))
  rw [poly_perms hn]
  apply le_trans _ (sum_bound e q hp hc)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [poly_perms hm]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun σ _ => ?_)
  unfold q
  conv_rhs => rw [dotProduct,
    ← Equiv.sum_comp (blend (I := I) (cross e))
      (fun y => F y * F (y ∘ onTail (cross e) σ)),Fintype.sum_prod_type]
  simp only [dotProduct,blend_tail]

theorem mark_bound (hn : k+k ≤ N) (e : Fin h ⊕ Fin s ≃ Fin k) {U : Tape I k → ℝ}
    (hu : Invariant U) :
    (k.descFactorial h : ℝ)^2 * (∑ x : Tape I h, ∑ y : Tape I h, sqMean N
      (fun g => poly (mark e U x) g * poly (mark e U y) g)) ≤
    sqMean N (fun g => poly U g * poly U g) := by
  have he := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  let F := place U finSumFinEquiv
  have hl := sub_perms hn (by omega : s+s ≤ N) e hu
  have hh : poly F = fun g => poly U g * poly U g := funext (poly_prod finSumFinEquiv U U)
  rw [← hh]
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_of_eq
  trans ∑ p : Tape I h × Tape I h, sqMean N (poly
    (fun z => F (blend (cross e) (Sum.elim p.1 p.2,z))))
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    exact congrArg (sqMean N) (funext (poly_cross e U x y)).symm
  let w := fun x : Fin h ⊕ Fin h → I => sqMean N (poly (fun y => F (blend (cross e) (x,y))))
  let b : Tape I h × Tape I h ≃ (Fin h ⊕ Fin h → I) :=
    (Equiv.sumArrowEquivProdArrow (Fin h) (Fin h) I).symm
  exact Equiv.sum_comp b w

end LogRank.Square.Fast.DoubleMark
