import KSFullHeightCompare

namespace KSHeight
open KSSeed KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

theorem initialCosts (b : Bool) :
    mass b 0 (axis b 0) = 4 ∧ mass b 1 (axis b 0) = 12 := by
  rw [measured,measured]
  exact costs

theorem noLeft (s t : Vertex) (a : Joint 1 s → Pair) (b : Joint 0 t → Pair)
    (L M : Atlas.Multiplier Eight) (hL : flat L) (hM : flat M) (x : Ambient Eight) :
    ¬into 1 s 0 t a b L M x := by
  intro f
  have p := (leftFixed 1 s 0).mpr ((possible false 1 0).mpr (by decide))
  have h := Data.boundOnCarrier _ _ _ _ _ _ ((recognizes _ _ _ _ _ _ _ _ _).mp f)
    hL hM _ p
  rw [leftMass,leftMass,(initialCosts false).1,(initialCosts false).2] at h
  omega

theorem noRight (s t : Vertex) (a : Joint s 1 → Pair) (b : Joint t 0 → Pair)
    (L M : Atlas.Multiplier Eight) (hL : flat L) (hM : flat M) (x : Ambient Eight) :
    ¬into s 1 t 0 a b L M x := by
  intro f
  have p := (rightFixed s 1 0).mpr ((possible true 1 0).mpr (by decide))
  have h := Data.boundOnCarrier _ _ _ _ _ _ ((recognizes _ _ _ _ _ _ _ _ _).mp f)
    hL hM _ p
  rw [rightMass,rightMass,(initialCosts true).1,(initialCosts true).2] at h
  omega

end
end KSHeight