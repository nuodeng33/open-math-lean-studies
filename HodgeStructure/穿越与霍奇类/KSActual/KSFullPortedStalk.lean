import KSFullPortedEdges

namespace KSPorted
open CategoryTheory KSSite KSDown KSRealign
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSTurning (Twist)
variable (L : Twist) (s : stable T) (w : stable U)
variable (k : Fin 6) (a : Stage (KSRegular.simple M) A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex DerivedCategory
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map (KSRegular.simple M) T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))


open KSProbe (seen)
open scoped KSProbe
variable (p : V) {j : ℤ}

theorem one (u : KSBlade.bounded A j)
    (h : KSHit.sees A (X (L.axis.f p)) (Y (L.axis.f p)) (f (L.axis.f p))) :
    seen k p (edge L (KSRealign.finite M) s k a b m n e) :=
  KSPrecise.single k p (stage L (KSRealign.finite M) a) (stage L s b)
    (KSRealign.arrow L.axis (KSRealign.finite M) s m) (inter L n m.regular.scales)
    (fun z => e (L.axis.f z)) u h

theorem two (u : KSBlade.bounded A j)
    (h : KSHit.sees A (X (L.axis.f p)) (Z (L.axis.f p))
      ((g (L.axis.f p)).comp (f (L.axis.f p)))) :
    seen k p (path L (KSRealign.finite M) s w k a b c m n e r t v) := by
  have u' := KSRealign.arrow L.axis (KSRealign.finite M) s m
  have v' := KSRealign.arrow L.axis s w r
  have e' : ∀ z, KSLane.signed ((X ∘ L.axis.f) z) ((Y ∘ L.axis.f) z) ((f ∘ L.axis.f) z) :=
    fun z => e (L.axis.f z)
  have q : ∀ z, KSLane.signed ((Y ∘ L.axis.f) z) ((Z ∘ L.axis.f) z) ((g ∘ L.axis.f) z) :=
    fun z => v (L.axis.f z)
  exact KSProbe.fromPath k p (stage L (KSRealign.finite M) a) (stage L s b) (stage L w c)
    u' (inter L n m.regular.scales) e' v' (inter L t r.regular.scales) q
    (KSJet.nonzero (stage L s b).space (stage L w c).space (stage L (KSRealign.finite M) a).space
      u' e' v' q p u h)

end
end KSPorted