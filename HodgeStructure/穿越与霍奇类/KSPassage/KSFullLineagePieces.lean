import KSFullLineageRings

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

variable (a : Stage S A X F)
def sectionStalk (i : ℤ) :=
  (∀ x : piece p S A i, ∃ O : Domain, ∃ h : planeMap k p ∈ O, ∃ f : fixed k O a i,
    down k h f=x) ∧
  (∀ {O L : Domain} (t : planeMap k p ∈ O) (u : planeMap k p ∈ L)
    (f : fixed k O a i) (g : fixed k L a i), down k t f = down k u g ↔
    ∃ W : Domain, ∃ e : W ≤ O, ∃ m : W ≤ L,
      planeMap k p ∈ W ∧ KSDown.restrict e f=KSDown.restrict m g) ∧
  (∀ {W : Type} [AddCommGroup W] [Module (R p) W]
    (g : ∀ {O : Domain} (h : planeMap k p ∈ O), fixed k O a i →ₛₗ[coefficient k h] W)
    (_ : ∀ {O L : Domain} (e : O ≤ L) (h : planeMap k p ∈ O) (x : fixed k L a i),
      g h (KSDown.restrict e x)=g (e h) x),
    ∃! f : piece p S A i →ₗ[R p] W, ∀ {O : Domain} (h : planeMap k p ∈ O) (x : fixed k O a i),
      f (down k h x)=g h x) ∧
  ∀ {O : Domain} (t : planeMap k p ∈ O) (x : fixed k O a i),
    down k t (differential a k O i x) =
      ((KSJet.stalk a.space p).d i (i+1)).hom (down k t x)

theorem modules (i : ℤ) : sectionStalk k p a i := by
  refine ⟨onBase k a,fun t u f g => downEqual t u f g,
    fun g m => colimit k p a i g m,?_⟩
  intro O t x
  rw [KSJet.derivative a.space p (show i+1=i+1 from rfl)]
  exact commuteDiff t x

end
end KSLineage