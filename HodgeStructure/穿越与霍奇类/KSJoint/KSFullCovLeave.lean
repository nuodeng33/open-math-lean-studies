import KSFullCovEnter

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {T I R : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [CommRing R]
   (L : Reflection T I R) (G : T → Change I R) (v : KSLocal.Chart T)

theorem outOne (A B : PairBox I R) (h : v.h 1 = 0) :
    exit G v false (L.leave v false false (outer A B)) =
      (replace L G).leave v false false (full G v false (outer A B)) := by
  change Change.hom (G v.x) (G v.b) (cap₂ (outer A B)) =
    cap₂ (Change.four (G v.x) (G v.w) (G v.a) (G v.b) (outer A B))
  rw [Change.separate,capLeft,capLeft,(v.h₂ h).1,Change.fusion]

theorem outTwo (A B : PairBox I R) (h : v.h 2 = 0) :
    exit G v true (L.leave v false true (outer A B)) =
      (replace L G).leave v false true (full G v false (outer A B)) := by
  change Change.hom (G v.w) (G v.a) (cap₃ (outer A B)) =
    cap₃ (Change.four (G v.x) (G v.w) (G v.a) (G v.b) (outer A B))
  rw [Change.separate,capRight,capRight,(v.h₃ h).1,Change.fusion]

theorem outThree (A B : PairBox I R) (h : v.h 1 = 0) :
    exit G v false (L.leave v true false (outer A B)) =
      (replace L G).leave v true false (full G v true (outer A B)) := by
  obtain ⟨_,e,f,g⟩ := v.h₂ h
  change Change.hom (G v.x) (G v.b) (cap₂ (outer A B)) =
    cap₂ (Change.four (G v.c) (G v.d) (G v.y) (G v.z) (outer A B))
  rw [Change.separate,capLeft,capLeft,e,f,g,Change.fusion]

theorem outFour (A B : PairBox I R) (h : v.h 2 = 0) :
    exit G v true (L.leave v true true (outer A B)) =
      (replace L G).leave v true true (full G v true (outer A B)) := by
  obtain ⟨_,e,f,g⟩ := v.h₃ h
  change Change.hom (G v.w) (G v.a) (L.θ v.w * cap₃ (outer A B) * L.θ (-v.a)) =
    (replace L G).θ v.w * cap₃
      (Change.four (G v.c) (G v.d) (G v.y) (G v.z) (outer A B)) * (replace L G).θ (-v.a)
  rw [Change.separate,capRight,capRight,e,f,g,Change.fusion,←reverse,←reverse,neg_neg,
     Change.fusion,Change.fusion]

theorem leaves (p i : Bool) (h : v.h (lastAt i) = 0) (X : FourBox I R) :
    exit G v i (L.leave v p i X) = (replace L G).leave v p i (full G v p X) := by
  have m : (exit G v i).toLinearMap.comp (L.leave v p i) =
      ((replace L G).leave v p i).comp (full G v p).toLinearMap := by
    apply linearExt
    intro A B
    cases p <;> cases i
    · exact outOne L G v A B h
    · exact outTwo L G v A B h
    · exact outThree L G v A B h
    exact outFour L G v A B h
  exact DFunLike.congr_fun m X

theorem ends (h : v.meets 5) (i : Bool) (X : PairBox I R) :
    evaluation (exit G v i X) = evaluation X := by
  cases i
  · change last (Change.hom (G v.x) (G v.b) X) = last X
    rw [(v.h₃ h.2).1,Change.trace]
  change last (Change.hom (G v.w) (G v.a) X) = last X
  rw [(v.h₂ h.1).1,Change.trace]

end
end KSCov