import KSFullWeightedWords

namespace KSWeighted
open KSLevel KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

open KSBar (atom read segment)
open KSPlane (Δ)
variable {S : KSBar.Complex M} {T : KSBar.Complex N}

theorem unit (A : Weight M) :
    Hom A (group A) 0 KSBar.unit :=
  (singleton A 0 0).equal (by simp)

theorem augmentation (A : Weight M) :
    Hom (group A) A 0 KSBar.augmentation := by
  apply any
  intro n w
  cases n with
  | zero =>
    refine ((KSLevel.identity A).equal (show 0=0-↑(0:ℕ) by simp)).agrees ?_
    exact fun x => (KSBar.augment 0 w x).symm
  | succ n =>
    refine (KSLevel.zero A A _).agrees ?_
    intro x
    rw [AddMonoidHom.comp_apply,KSBar.augment,ite_eq_right (by omega)]
    rfl

theorem contraction (A : Weight M) :
    Hom (group A) (group A) (-1) KSBar.contract := by
  apply any
  intro n w
  have a := (singleton A (n+1) (KSBar.head w)).equal
    (show -(↑(n+1):ℤ) = -1-(n:ℤ) by omega)
  exact a.agrees (fun x => (KSBar.contractAt _ _ _).symm)

theorem edge (A : Weight M) :
    Hom (group A) (group A) 1 KSBar.boundary := by
  apply any
  intro n w
  cases n with
  | zero =>
    exact (KSLevel.zero A _ _).agrees (fun x => (KSBar.boundaryZero _ _).symm)
  | succ n =>
    have a : Hom A (group A) (1-(↑(n+1):ℤ))
        (∑ i ∈ range (n+2), KSDg.neg i • atom n (omitAt i w)) :=
      combine _ _ fun i _ =>
        ((singleton A _ _).integer _).equal (by omega)
    apply a.agrees
    intro x
    rw [AddMonoidHom.comp_apply,KSBar.boundarySucc,AddMonoidHom.finsetSum_apply]
    rfl

end
end KSWeighted