module

public import LogRank.BrookRotatePrice

/-! Symmetry turns the active-site charge into a sum over first derivatives in the selected set. -/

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

variable {s : Finset I} {U : J → Tape I (n+1) → ℝ}

theorem Sector.mass_symmetric (s : Finset I) (hu : ∀ j, Invariant (U j))
    (a : Fin (n+1)) :
    Sector.mass s (fun p : J × Tape I (n+1) => U p.1 p.2) a =
      ∑ j, ∑ i ∈ s, en (fun x => U j (Match.cons i x)) := by
  let e := (Equiv.swap 0 a).symm.arrowCongr (Equiv.refl I)
  have he (x : Tape I (n+1)) : e x = x ∘ Equiv.swap 0 a := rfl
  rw [Sector.mass,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp (fun x => if x a ∈ s then U j x ^ 2 else 0),Match.sum_cons]
  simp only [he,hu _ _ _,Function.comp_apply,Equiv.swap_apply_right,Match.cons_zero,
    ← ite_sum_zero,en_sum]
  rw [← Finset.sum_filter]
  simp

theorem headPair_support (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) (hs : RowSupport T s) (hu : ∀ j, Invariant (U j)) :
    ((n:ℝ)+1) * (∑ j, ∑ l, headPair T U j l) ≤
      (∑ j, en (U j)) + δ * (((n:ℝ)+1) *
        ∑ j, ∑ i ∈ s, en (fun x => U j (Match.cons i x))) := by
  have h := Sector.local_support ht hr hδ hs
    (fun p : J × Tape I (n+1) => U p.1 p.2)
  rw [en_prod] at h
  simpa only [headPair_eq T hu,Sector.mass_symmetric s hu,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h

end LogRank.Square.Fast.Brook
