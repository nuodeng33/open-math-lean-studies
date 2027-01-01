import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CyclicCM
open Finset
variable {I : Type} [Fintype I] (S : I ≃ I)
def mass (x : I → ℤ) := ∑ i, x i
def neighbors (z : I → ℤ) (i : I) := z i + z (S i)
def oddPart (m : ℕ) (w : I → ℤ) (i : I) :=
  ∑ j ∈ range m, w ((S : I → I)^[2*j+1] i)

omit [Fintype I] in
theorem odd_step (m : ℕ) (w : I → ℤ) (i : I) :
    oddPart S m w i + oddPart S m w (S i) + w i =
     ∑ j ∈ range (2*m+1), w ((S : I → I)^[j] i) := by
  unfold oddPart
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * m.succ + 1 = (2*m+1)+1+1 by omega]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
    rw [Function.iterate_succ_apply (S : I → I) (2*m+1)]
    omega

structure Cycle (m : ℕ) : Prop where
  size : Fintype.card I = 2*m+1
  orbit : ∀ i : I, ∀ a b : ℕ, a < 2*m+1 → b < 2*m+1 →
    (S : I → I)^[a] i = (S : I → I)^[b] i → a = b

theorem clock_sum (m : ℕ) (hs : Cycle S m) (w : I → ℤ) (i : I) :
    ∑ j ∈ range (2*m+1), w ((S : I → I)^[j] i) = mass w := by
  let g := fun j : Fin (2*m+1) => (S : I → I)^[j.val] i
  have hinj : Function.Injective g :=
    fun x y h => Fin.ext (hs.orbit i x.val y.val x.isLt y.isLt h)
  have bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,by simp [hs.size]⟩
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.ofBijective g bij).sum_comp w

theorem neigh_mass (z : I → ℤ) : mass (neighbors S z) = 2 * mass z := by
  simp only [mass,neighbors,sum_add_distrib,S.sum_comp]
  ring

end CyclicCM
