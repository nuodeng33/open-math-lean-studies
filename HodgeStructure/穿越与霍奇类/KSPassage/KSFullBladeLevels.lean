import KSFullBladeBounded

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

theorem bottom {b : ℤ} (h : bounded A b) (e : b < i) (x : piece p S A i) : x=0 := by
  obtain ⟨_,t,rfl⟩ := present x
  change _=mk (allConst p S (0:A i))
  apply KSPin.eq.mpr
  filter_upwards [t] with z s
  exact h i e _ s.1

theorem root : bounded KSChannel.beginAt 2 := total (bar (paired ℂ))

theorem left (M : Type) [AddCommGroup M] [Module ℂ M] : bounded (KSChannel.input M) 1 :=
  total (bar (single M))

theorem center (M : Type) [AddCommGroup M] [Module ℂ M] : bounded (KSChannel.mid M) 0 :=
  bar (base M)

theorem right (M : Type) [AddCommGroup M] [Module ℂ M] : bounded (KSChannel.output M) 1 :=
  product (bar (single M))

theorem terminal : bounded KSChannel.endAt 2 := product (bar (paired ℂ))

end
end KSBlade