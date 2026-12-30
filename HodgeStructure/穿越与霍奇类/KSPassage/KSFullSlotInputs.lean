import KSFullSlotDouble

namespace KSSlot
open KSKoszul KSLevel KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

open KSUnary (Word horizontal sumTwo)
open KSOperator (sheet)

theorem moment (a : Fin 4) : position a = 1 - horizontal a := by
  rw [index]
  have r := sumTwo a
  omega

theorem unary (x : Word → Box M) (p : ℕ) (s : Word) :
    KSShift.columns x p s ∈ single M (1-p) := by
  intro a h
  change (if p=horizontal a then x s a else 0)=0
  split
  · rename_i e
    exact (h (by rw [e,moment])).elim
  rfl

theorem original {f : ℂ × ℂ} {x : Word → Box M} (h : KSShift.source f x) :
    KSWeighted.pure (single M) 1 (KSShift.columns x) :=
  ⟨(KSShift.pure f x h).1,unary x⟩

open KSPlane (Lift grid)
open KSDeck (Γ V)
variable [FiniteDimensional ℂ M] {U : KSDeck.System M} (T : Lift U)
    (m : Γ) (z : V)

theorem bothRead {d : ℕ} {H : (grid M).Total} (h : (grid M).hom (d+2) H) :
    KSWeighted.pure (paired M) d (KSInflate.read T m z H) := by
  refine ⟨KSInflate.focus T m z H,?_⟩
  intro p s
  apply access.mpr
  intro a b v
  have e : p+(wt a+wt b) ≠ d+2 := by
    rw [index,index] at v
    omega
  erw [KSInflate.read,KSInflate.value,h p _ _ _ e,map_zero]
  exact map_zero _

end
end KSSlot