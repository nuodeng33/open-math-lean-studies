import KSFullBladeConstraint

namespace KSBlade
open Filter Topology KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {I : Type}

def bounded (A : Weight M) (b : ℤ) := ∀ j, b<j → ∀ x ∈ A j, x=0

theorem bar {b : ℤ} (h : bounded A b) : bounded (KSWeighted.group A) b := by
  intro j e x t
  apply Finsupp.ext
  intro w
  exact h (j+w.1) (by omega) (x w) (t w)

theorem total {b : ℤ} (h : bounded A b) : bounded (KSLevel.total (fun _ : I => A)) b := by
  intro j e x t
  apply Finsupp.ext
  exact fun w => h j e (x w) (t w)

theorem product {b : ℤ} (h : bounded A b) : bounded (KSLevel.product (fun _ : I => A)) b := by
  intro j e x t
  funext w
  exact h j e (x w) (t w)

theorem base (M : Type) [AddCommGroup M] [Module ℂ M] : bounded (KSSlot.base M) 0 :=
  fun _ h _ t => t (ne_of_gt h)

theorem leOne (a : Fin 4) : KSSlot.position a ≤ 1 := by
  fin_cases a <;> decide

theorem single (M : Type) [AddCommGroup M] [Module ℂ M] : bounded (KSSlot.single M) 1 := by
  intro j e x t
  funext a
  exact t a (ne_of_lt ((leOne a).trans_lt e))

theorem paired (M : Type) [AddCommGroup M] [Module ℂ M] : bounded (KSSlot.paired M) 2 := by
  intro j e x t
  funext a b
  exact KSSlot.access.mp t a b (by have := leOne a;have := leOne b;omega)

end
end KSBlade