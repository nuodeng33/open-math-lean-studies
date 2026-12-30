import KSFullBarAugment

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

theorem first (w : Word) : omitAt 0 (head w) = w := by
  funext i
  rw [omitAt,ite_eq_right (by omega)]
  rfl

theorem rest (i : ℕ) (w : Word) :
    omitAt (i+1) (head w) = head (omitAt i w) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j < i <;> simp [head,omitAt,h]

theorem folded (n : ℕ) (w : Word) (x : M) :
    boundary (contract (atom n w x)) + contract (boundary (atom n w x)) =
      atom n w x - unit (augmentation (atom n w x)) := by
  rw [contractAt,boundarySucc,sum_range_succ',first,augment]
  cases n with
  | zero =>
    have y : atom (M:=M) 0 (head (omitAt 0 w)) = unit := by
      apply respects
      intro i h
      obtain rfl : i=0 := by omega
      rfl
    simp [rest,y,boundaryZero,KSDg.neg]
    abel
  | succ n =>
    rw [boundarySucc,map_sum]
    simp only [rest,KSDg.next,neg_smul,map_zsmul,contractAt,sum_neg_distrib]
    rw [show KSDg.neg 0=1 by rfl,one_smul,ite_eq_right (by omega),map_zero,sub_zero]
    abel

theorem lifted : boundary.comp (contract (M:=M)) + contract.comp boundary =
    AddMonoidHom.id _ - unit.comp augmentation := by
  apply determine
  intro n w x
  exact folded n w x

end
end KSBar