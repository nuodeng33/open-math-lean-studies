import KSFullPullRows

namespace KSPull
open KSSeed KSChern KSClifford KSTorus KSSmooth
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

theorem surfaceWitness (j : Bool) :
    let M := group 0
    let L := mid j
    let m := lifted L
    let A := trueConn M m
    let F := curvature (chern (gaugeV L)) 0
    let E := moved M m (trueModel m)
    SimpleBundle L.finalBundle ∧
    (∀ (H : AddSubgroup Period) [Finite (Period ⧸ H)] (h : KSDegree.CharacterOn H)
       (w : Pair → Column),
      let d := KSDegree.normalized h (KSDegree.someScale H)
      KSDegree.carries L.twist h w →
        d KSDegree.X KSDegree.XI+d KSDegree.Y KSDegree.YI < 0) ∧
    Descends (deck M m) A ∧
    (bar E.smoothness J * bar E.smoothness J = 0) ∧
    (∀ t i, KSFull.antiPart J (KSChern.normalized A t i) = 0) ∧
    evaluated A (unitCoord 0) (unitCoord 1) (unitCoord 2) (unitCoord 3) / 2 = -8 ∧
    (∀ u x, gaugeV L x * mix (chern (gaugeV L)) u x =
      KSSmooth.anti (gaugeV L) x u) ∧
    F (displacement KSDegree.X) (displacement KSDegree.XI) +
      F (displacement KSDegree.Y) (displacement KSDegree.YI) ≠ 0 := by
  have r := KSDegree.rankTwoTests j
  have e := examples j
  have u := exactModels j
  exact ⟨r.2.2.2.1,fun H _ h w => (KSDegree.strict j H h w).2,moved (group 0) (lifted (mid j)) (trueModel (lifted (mid j))),
    e.1,e.2.1,e.2.2,u.2.2.2.2.1,primitiveFails j⟩

end
end KSPull