import KSFullCovTensor

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {T I R : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [CommRing R]
   (L : Reflection T I R) (G : T → Change I R) (v : KSLocal.Chart T)

theorem inOne (X : PairBox I R) (h : v.h 0 = 0) :
    full G v false (L.enter v false false X) =
      (replace L G).enter v false false (entry G v false X) := by
  have t : v.b = -v.w := by rw [(v.h₁ h).1,neg_neg]
  change Change.four (G v.x) (G v.w) (G v.a) (G v.b) (outer X (L.θ v.w)) =
    outer (Change.hom (G v.x) (G v.a) X) ((replace L G).θ v.w)
  rw [Change.separate,t,reverse]

theorem inTwo (X : PairBox I R) (h : v.h 3 = 0) :
    full G v false (L.enter v false true X) =
      (replace L G).enter v false true (entry G v true X) := by
  change Change.four (G v.x) (G v.w) (G v.a) (G v.b) (outer 1 X) =
    outer 1 (Change.hom (G v.w) (G v.b) X)
  rw [Change.separate,(v.h₄ h).1,Change.unit]

theorem inThree (X : PairBox I R) (h : v.h 0 = 0) :
    full G v true (L.enter v true false X) =
      (replace L G).enter v true false (entry G v false X) := by
  obtain ⟨_,e,f,g⟩ := v.h₁ h
  change Change.four (G v.c) (G v.d) (G v.y) (G v.z) (outer 1 (X*L.θ v.a)) =
    outer 1 (Change.hom (G v.x) (G v.a) X*(replace L G).θ v.a)
  rw [Change.separate,e,f,g,Change.unit,←reverse,Change.fusion]

theorem inFour (X : PairBox I R) (h : v.h 3 = 0) :
    full G v true (L.enter v true true X) =
      (replace L G).enter v true true (entry G v true X) := by
  obtain ⟨_,e,f,g⟩ := v.h₄ h
  change Change.four (G v.c) (G v.d) (G v.y) (G v.z) (outer (X*L.θ v.b) (L.θ v.d)) =
    outer (Change.hom (G v.w) (G v.b) X*(replace L G).θ v.b) ((replace L G).θ v.d)
  rw [Change.separate,e,f,g,←reverse,Change.fusion,reverse]

theorem enters (p i : Bool) (h : v.h (first i) = 0) (X : PairBox I R) :
    full G v p (L.enter v p i X) = (replace L G).enter v p i (entry G v i X) := by
  cases p <;> cases i
  · exact inOne L G v X h
  · exact inTwo L G v X h
  · exact inThree L G v X h
  exact inFour L G v X h

theorem starts (h : v.meets 4) (i : Bool) (z : R) :
    entry G v i (L.start v i z) = (replace L G).start v i z := by
  cases i
  · change Change.hom (G v.x) (G v.a) (z • (1:PairBox I R)) = z • (1:PairBox I R)
    rw [(v.h₄ h.2).1,map_smul,Change.unit]
  have k : v.b = -v.w := by rw [(v.h₁ h.1).1,neg_neg]
  change Change.hom (G v.w) (G v.b) (z • L.θ v.w) = z • (replace L G).θ v.w
  rw [k,map_smul,reverse]

end
end KSCov