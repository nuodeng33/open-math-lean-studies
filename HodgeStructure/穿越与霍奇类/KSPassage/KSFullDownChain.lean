import KSFullDownMap

namespace KSDown
open KSProjection KSInvariant KSRegular KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSSections (Open degree)
open KSLevel (Weight)
open KSPatch (D)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {k : Fin 6} {Ω Ψ Θ : Domain} {U : Open}
    {S : Model M} {T : Model N} {R : Model P} {i j d : ℤ}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : Transport M} {G : Transport N} {H : Transport P}

variable (u : Stage S A X F) (v : Stage T B Y G) {f : V → M →+ N}
    (p : KSSections.Map S T A B 1 f) (q : intertwines F G f)

def chain (k : Fin 6) :=
  ∀ (Ω : Domain) (i : ℤ),
    (differential v k Ω (i+1)).comp (send u v p q k Ω i) +
      (send u v p q k Ω (i+1)).comp (differential u k Ω i) = 0

theorem odd (k : Fin 6) (r : ∀ z, KSLane.signed (X z) (Y z) (f z)) : chain u v p q k := by
  intro Ω i
  apply LinearMap.ext
  intro x
  apply ext v
  exact fun y => r y.val (x.val.val y)

end
end KSDown