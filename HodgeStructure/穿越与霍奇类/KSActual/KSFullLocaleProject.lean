import KSFullLocaleCriteria

namespace KSLocale
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (both labels)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type}

open KSSlot (position)
def one (i : ℤ) (x : Box M) (j : Fin 4) := if position j=i then x j else 0

def two (i : ℤ) (x : Both M) (j k : Fin 4) :=
  if position j + position k=i then x j k else 0

theorem oneIn (i : ℤ) (x : Box M) : one i x ∈ KSSlot.single M i :=
  fun _ h => ite_eq_right h

theorem twoIn (i : ℤ) (x : Both M) : two i x ∈ KSSlot.paired M i :=
  KSSlot.access.mpr fun _ _ h => ite_eq_right h

theorem oneSelf {i : ℤ} {x : Box M} (h : x ∈ KSSlot.single M i) : one i x=x := by
  funext j
  unfold one
  split
  · rfl
  exact (h j ‹_›).symm

theorem twoSelf {i : ℤ} {x : Both M} (h : x ∈ KSSlot.paired M i) : two i x=x := by
  funext j k
  unfold two
  split
  · rfl
  exact (KSSlot.access.mp h j k ‹_›).symm

theorem oneBand (i : ℤ) {p : V} {f : V → Box M} (h : FiniteAt p f) :
    FiniteAt p (fun z => one i (f z)) := by
  apply KSRegular.tuple
  intro j
  by_cases e : position j=i
  · simp only [one,ite_eq_left e]
    exact KSRegular.evaluate h j
  simp only [one,ite_eq_right e]
  exact FiniteAt.constant _

theorem twoBand (i : ℤ) {p : V} {f : V → Both M} (h : FiniteAt p f) :
    FiniteAt p (fun z => two i (f z)) := by
  apply KSRegular.tuple
  intro j
  apply KSRegular.tuple
  intro k
  by_cases e : position j+position k=i
  · simp only [two,ite_eq_left e]
    exact KSRegular.evaluate (KSRegular.evaluate h j) k
  simp only [two,ite_eq_right e]
  exact FiniteAt.constant _

end
end KSLocale