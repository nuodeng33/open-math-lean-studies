module

public import LogRank.BrookBase
public import LogRank.ExchangeTurn

/-! Local exchange on a symmetric tensor can be evaluated at its first slot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

omit [Fintype I] in
private theorem update_swapped (a : Fin (n+1)) (i j : I) (x : Tape I n) :
    Function.update (Match.cons i x ∘ Equiv.swap 0 a) a j =
    Match.cons j x ∘ Equiv.swap 0 a := by
  funext b
  by_cases h : b = a
  · subst b
    simp
  rw [Function.update_of_ne h,Function.comp_apply,Function.comp_apply]
  have hn : Equiv.swap 0 a b ≠ 0 := fun he =>
    h ((Equiv.swap 0 a).injective (by rw [he,Equiv.swap_apply_right]))
  generalize Equiv.swap 0 a b = c at hn ⊢
  exact Fin.cases (by intro hn'; exact (hn' rfl).elim) (fun l _ => by simp) c hn

theorem site_dot {P Q : Tape I (n+1) → ℝ} (hp : Invariant P) (hq : Invariant Q)
    (M : Matrix I I ℝ) (a : Fin (n+1)) :
    P ⬝ᵥ (Exchange.site a M *ᵥ Q) =
      ∑ i, ∑ j, M i j * ((fun x => P (Match.cons i x)) ⬝ᵥ
        (fun x => Q (Match.cons j x))) := by
  let e := (Equiv.swap 0 a).symm.arrowCongr (Equiv.refl I)
  have he (x : Tape I (n+1)) : e x = x ∘ Equiv.swap 0 a := rfl
  rw [dotProduct,← e.sum_comp (fun x => P x * (Exchange.site a M *ᵥ Q) x),
    Match.sum_cons]
  refine sum_congr rfl fun i _ => ?_
  simp only [he,Exchange.site_mul,hp _ _,update_swapped,hq _ _,Function.comp_apply,
    Equiv.swap_apply_right,Match.cons_zero,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_left_comm ..

end LogRank.Square.Fast.Brook
