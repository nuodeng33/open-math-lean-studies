import KSFinalCuUpward
import Mathlib.Algebra.BigOperators.Fin

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {I J T : Type*}

abbrev Ends (T J : Type*) (P : J → Type*) := T ⊕ T ⊕ (Σ j, P j)

def source (P : J → Type*) (t : T) : Ends T J P := .inl t
def sink (P : J → Type*) (t : T) : Ends T J P := .inr (.inl t)

noncomputable def line {P : J → Type*} (task : J → T) (j : J) (n : ℕ)
    [Fintype (P j)] : Ends T J P := by
  classical
  exact if n = 0 then source P (task j)
        else if h : n < Fintype.card (P j) then
          .inr (.inr ⟨j,(Fintype.equivFin (P j)).symm ⟨n,h⟩⟩)
        else sink P (task j)

variable {P : J → Type*} [∀ j, Fintype (P j)] (task : J → T)

noncomputable def left (j : J) (s : P j) : Ends T J P :=
  line (P := P) task j (Fintype.equivFin (P j) s).val

noncomputable def right (j : J) (s : P j) : Ends T J P :=
  line (P := P) task j ((Fintype.equivFin (P j) s).val + 1)

noncomputable def jump (f : Ends T J P → ℤ) (j : J) (s : P j) : ℤ :=
  f (left task j s) - f (right task j s)

def out (f : Ends T J P → ℤ) (t : T) : ℤ := f (source P t) - f (sink P t)

theorem roll (f : ℕ → ℤ) (n : ℕ) :
    ∑ i : Fin n, (f i.val - f (i.val+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    omega

theorem across [∀ j, Nonempty (P j)] (f : Ends T J P → ℤ) (j : J) :
    ∑ s, jump task f j s = out f (task j) := by
  let L := fun n => f (line (P := P) task j n)
  let F := fun i : Fin (Fintype.card (P j)) => L i.val - L (i.val + 1)
  have e := Equiv.sum_comp (Fintype.equivFin (P j)) F
  change ∑ s, F (Fintype.equivFin (P j) s) = _
  rw [e]
  have h := roll L (Fintype.card (P j))
  rw [show ∑ i, F i = _ from h]
  simp [L,line,out,Fintype.card_ne_zero]


end GraphFour
end KSFinal
