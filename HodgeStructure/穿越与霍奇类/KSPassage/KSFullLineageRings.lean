import KSFullLandingEndpoint

namespace KSLineage
open KSProjection KSInvariant KSDown KSStem KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model germ)
open KSSections (Open degree)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

variable (k : Fin 6) (p : V)

def baseStalk :=
  (∀ x : R p, ∃ Ω : Domain, ∃ h : planeMap k p ∈ Ω, ∃ a : functions Ω, coefficient k h a=x) ∧
  (∀ {O L : Domain} (t : planeMap k p ∈ O) (u : planeMap k p ∈ L)
    (f : functions O) (g : functions L), coefficient k t f = coefficient k u g ↔
    ∃ W : Domain, ∃ e : W ≤ O, ∃ m : W ≤ L, planeMap k p ∈ W ∧ cut e f=cut m g) ∧
  ∀ {W : Type} [Ring W]
    (g : ∀ {O : Domain}, planeMap k p ∈ O → functions O →+* W)
    (_ : ∀ {O L : Domain} (e : O ≤ L) (h : planeMap k p ∈ O) (x : functions L),
      g h (cut e x)=g (e h) x),
    ∃! f : R p →+* W, ∀ {O : Domain} (h : planeMap k p ∈ O) (x : functions O),
      f (coefficient k h x)=g h x

theorem rings : baseStalk k p :=
  ⟨scalarExists k,fun t u f g => scalarEqual k t u f g,
    fun g u => ringColimit k p g u⟩

end
end KSLineage