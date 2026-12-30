import KSFinalCiRead
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Ring

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

variable {ι : Type*} [Fintype ι]

/-- The finite family may contain repetitions. Permutations carry
the full family along each element of the monodromy group. -/
def ClosedBank (G : Type*) [Group G] [DistribMulAction G V] (f : ι → V →+ ℤ) : Prop :=
  ∀ g : G, ∃ π : Equiv.Perm ι, ∀ i x, f i (g • x) = f (π i) x

def gram (f : ι → V →+ ℤ) : V →+ V →+ ℤ where
  toFun x :=
    { toFun := fun y ↦ ∑ i, f i x * f i y
      map_zero' := by simp
      map_add' := by intro y z; simp [mul_add, sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' := by intro x y; ext z; simp [add_mul, sum_add_distrib]

lemma gram_eval (f : ι → V →+ ℤ) (x y : V) :
    gram f x y = ∑ i, f i x * f i y := rfl

lemma gram_fixed {f : ι → V →+ ℤ} (h : ClosedBank G f) (g : G) (x y : V) :
    gram f (g • x) (g • y) = gram f x y := by
  obtain ⟨π,hπ⟩ := h g
  simp only [gram_eval, hπ]
  exact Equiv.sum_comp π (fun i ↦ f i x * f i y)

lemma gram_zero {f : ι → V →+ ℤ} {x : V} (hx : gram f x x = 0) :
    ∀ i, f i x = 0 := by
  rw [gram_eval] at hx
  have hm := (sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_self_nonneg (f i x))).mp hx
  intro i
  exact mul_self_eq_zero.mp (hm i (mem_univ i))

end CompleteLimit
end KSFinal
