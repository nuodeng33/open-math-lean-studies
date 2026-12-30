import KSFullUnaryRealized

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V Slot PairFibre FourFibre slots reversing compare reversal gauge step)


def slotAt (k : Fin 6) (b : Bool) : Fin 4 :=
  if b then (KSLocal.Chart.crossing k).2 else (KSLocal.Chart.crossing k).1

theorem leg (k : Fin 6) (a : Γ) (z : V) (b : Bool) (h : KSReframe.normal b z) :
    (compare (slots k) a z).h (slotAt k b) = 0 := by
  have e := KSDeck.parameters k a z
  cases b
  · exact (congrArg KSLocal.Chart.x e).trans (Prod.ext (Prod.ext h.1 h.2) rfl)
  exact (congrArg KSLocal.Chart.w e).trans (Prod.ext (Prod.ext h.1 h.2) rfl)

theorem firstMixed (i j : Bool) :
    slotAt (Reflection.which i j) false = KSCov.first i := by
  cases i <;> cases j <;> rfl

theorem lastMixed (i j : Bool) :
    slotAt (Reflection.which i j) true = KSCov.lastAt j := by
  cases i <;> cases j <;> rfl

theorem firstEdge (i : Bool) : slotAt 4 i = KSCov.first i := by cases i <;> rfl
theorem lastEdge (i : Bool) : slotAt 5 i = KSCov.lastAt i := by cases i <;> rfl

theorem startVertex {T : Type} [AddCommGroup T]
    (P : Reflection T (Fin 2) ℂ) (G : T → KSCov.Change (Fin 2) ℂ)
    (v : KSLocal.Chart T) (i : Bool) (h : v.h (slotAt 4 (!i)) = 0) :
    KSCov.entry G v i (P.start v i 1) = (KSCov.replace P G).start v i 1 := by
  cases i
  · change KSCov.Change.hom (G v.x) (G v.a) ((1:ℂ) • (1:PairFibre)) =
        (1:ℂ) • (1:PairFibre)
    rw [(v.h₄ h).1,map_smul,KSCov.Change.unit]
  have k : v.b = -v.w := by rw [(v.h₁ h).1,neg_neg]
  change KSCov.Change.hom (G v.w) (G v.b) ((1:ℂ) • P.θ v.w) =
    (1:ℂ) • (KSCov.replace P G).θ v.w
  rw [k,map_smul,KSCov.reverse]

theorem finalVertex {T : Type} [AddCommGroup T]
    (G : T → KSCov.Change (Fin 2) ℂ) (v : KSLocal.Chart T) (i : Bool)
    (h : v.h (slotAt 5 (!i)) = 0) (X : PairFibre) :
    KSKoszul.evaluation (KSCov.exit G v i X) = KSKoszul.evaluation X := by
  cases i
  · change KSLocal.last (KSCov.Change.hom (G v.x) (G v.b) X) = KSLocal.last X
    rw [(v.h₃ h).1,KSCov.Change.trace]
  change KSLocal.last (KSCov.Change.hom (G v.w) (G v.a) X) = KSLocal.last X
  rw [(v.h₂ h).1,KSCov.Change.trace]

end
end KSArrow