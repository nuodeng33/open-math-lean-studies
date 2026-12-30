import KSFullWeightedVertical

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

theorem cap (h : Compatible A S) {p : ℕ} {F : Word → M →+ N}
    (r : order p F) (u : ∀ s, Hom A B (d-p) (F s)) :
    Hom (group A) (group B) d (KSCap.cap S p F) := by
  apply any
  intro n w
  by_cases e : p ≤ n
  · have a := ((singleton B (n-p) (advance p w)).comp ((u w).comp (h.grade p))).integer
      (KSCap.coefficient p)
    have k := a.equal (show 0+(d-p)+(-(↑(n-p):ℤ))=d-n by omega)
    apply k.agrees
    intro x
    rw [AddMonoidHom.comp_apply,KSCap.evaluate S r,ite_eq_left e]
    rfl
  refine (KSLevel.zero _ _ _).agrees ?_
  intro x
  rw [AddMonoidHom.comp_apply,KSCap.evaluate S r,ite_eq_right e]
  rfl

theorem total (h : Compatible A S) (F : KSSeries.Array M N)
    (r : ∀ p, order p (F p))
    (u : ∀ (p : ℕ) s, Hom A B (d-p) (F p s)) (k : ℕ) :
    Hom (group A) (group B) d (KSSeries.total S k F) :=
  combine _ _ fun p _ => cap h (r p) (u p)

end
end KSWeighted