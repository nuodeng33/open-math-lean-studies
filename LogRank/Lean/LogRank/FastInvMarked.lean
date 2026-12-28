module

public import LogRank.FastInvSubset

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} {h s k N : ℕ}

def cross (e : Fin h ⊕ Fin s ≃ Fin k) :
    (Fin h ⊕ Fin h) ⊕ Fin (s+s) ≃ Fin (k+k) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm (Fin h) (Fin h) (Fin s) (Fin s)).trans
      ((e.sumCongr e).trans finSumFinEquiv))

def mark (e : Fin h ⊕ Fin s ≃ Fin k) (U : Tape I k → ℝ) (x : Tape I h) (y : Tape I s) :=
  U (blend e (x,y))

theorem mark_inv (e : Fin h ⊕ Fin s ≃ Fin k) {U : Tape I k → ℝ}
    (hu : Invariant U) (x : Tape I h) : Invariant (mark e U x) := by
  intro y σ
  rw [mark,← blend_tail,hu,mark]

theorem split_cross (e : Fin h ⊕ Fin s ≃ Fin k) (x y : Tape I h) (u : Tape I (s+s)) :
    blend (cross e) (Sum.elim x y,u) ∘ finSumFinEquiv =
      Sum.elim (blend e (x,u ∘ finSumFinEquiv ∘ Sum.inl))
        (blend e (y,u ∘ finSumFinEquiv ∘ Sum.inr)) := by
  funext i
  cases i with
  | inl i =>
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i =>
      simp only [Function.comp_apply,Sum.elim_inl,blend_left]
      exact blend_left (cross e) (Sum.elim x y) u (.inl i)
    | inr i =>
      simp only [Function.comp_apply,Sum.elim_inl,blend_right]
      have he : finSumFinEquiv (Sum.inl (e (.inr i))) =
          cross e (.inr (finSumFinEquiv (Sum.inl i))) := by
        simp only [cross,Equiv.trans_apply,sumCongr_apply,Sum.map_inr,symm_apply_apply]
        rfl
      rw [he,blend_right]
  | inr i =>
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i =>
      simp only [Function.comp_apply,Sum.elim_inr,blend_left]
      exact blend_left (cross e) (Sum.elim x y) u (.inr i)
    | inr i =>
      simp only [Function.comp_apply,Sum.elim_inr,blend_right]
      have he : finSumFinEquiv (Sum.inr (e (.inr i))) =
          cross e (.inr (finSumFinEquiv (Sum.inr i))) := by
        simp only [cross,Equiv.trans_apply,sumCongr_apply,Sum.map_inr,symm_apply_apply]
        rfl
      rw [he,blend_right]

variable [Fintype I]

theorem poly_cross (e : Fin h ⊕ Fin s ≃ Fin k) (U : Tape I k → ℝ)
    (x y : Tape I h) (g : I → ℂ) :
    poly (fun z => place U finSumFinEquiv (blend (cross e) (Sum.elim x y,z))) g =
      poly (mark e U x) g * poly (mark e U y) g := by
  rw [← poly_prod finSumFinEquiv]
  apply congrArg (fun F => poly F g)
  funext z
  rw [place,split_cross]
  rfl

theorem mark_bound (hn : k+k ≤ N) (e : Fin h ⊕ Fin s ≃ Fin k) {U : Tape I k → ℝ}
    (hu : Invariant U) :
    (∑ x : Tape I h, ∑ y : Tape I h, sqMean N
      (fun g => poly (mark e U x) g * poly (mark e U y) g)) ≤
    sqMean N (fun g => poly U g * poly U g) := by
  have he := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  let F := place U finSumFinEquiv
  have hp (σ : Perm (Fin (k+k))) : 0 ≤ F ⬝ᵥ (fun y => F (y ∘ σ)) :=
    place_pair hu finSumFinEquiv (finSumFinEquiv.trans σ)
  have hl := sub_perms hn (by omega : s+s ≤ N) F hp (cross e)
  have hh : poly F = fun g => poly U g * poly U g := funext (poly_prod finSumFinEquiv U U)
  rw [hh] at hl
  apply le_trans _ hl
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

end LogRank.Square.Fast
