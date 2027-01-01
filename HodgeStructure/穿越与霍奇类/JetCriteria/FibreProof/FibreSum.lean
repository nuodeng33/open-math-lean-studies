import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

namespace FibreSum
open Finset

variable {I B G : Type*} [Fintype I] [Fintype B] [DecidableEq B] [AddCommMonoid G]

def hits (tag : I → B) (b : B) := (univ.filter (fun i => tag i = b)).card

theorem fold (tag : I → B) (x : B → G) :
    ∑ i, x (tag i) = ∑ b, hits tag b • x b := by
  calc
    _ = ∑ i, ∑ b, if tag i = b then x b else 0 := by simp
    _ = ∑ b, ∑ i, if tag i = b then x b else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro b _
      rw [← sum_filter, sum_const]
      rfl

theorem forced (tag : I → B) (x : B → G) (f : I → I)
    (full : Function.Injective f) :
    ∑ i, x (tag (f i)) = ∑ b, hits tag b • x b := by
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨full,rfl⟩
  exact (Fintype.sum_equiv (Equiv.ofBijective f hb)
    (fun i => x (tag (f i))) (fun i => x (tag i)) (fun _ => rfl)).trans (fold tag x)

theorem allTerms {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (tag : I → B) (x : B → G) (f : I → I)
    (e : I → M) (w : AlternatingMap R M N I)
    (survives : w (fun i => e (f i)) ≠ 0) :
    ∑ i, x (tag (f i)) = ∑ b, hits tag b • x b := by
  apply forced
  intro i j eq
  by_contra neq
  exact survives (w.map_eq_zero_of_eq _ (congrArg e eq) neq)

end FibreSum