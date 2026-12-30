import KSFullPlaneMarked

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V I reg Slot input holonomy)

variable {t : Slot} (u : marked t)

def character (a : Δ) : Period := Classical.choose (u a)

theorem value (a : Δ) (z : V) :
    input t (shift a z) = input t z + holonomy (character u a) :=
  Classical.choose_spec (u a) z

theorem agree (a : Γ) : character u (0,a) = KSDeck.charge t a := by
  have p := value u (0,a) 0
  rw [tangential,KSDeck.translate] at p
  exact displacementInjective (add_left_cancel p.symm)

theorem law (a b : Δ) : character u (a+b) = character u a + character u b := by
  have p := value u (a+b) 0
  rw [shiftPlus,value u b,value u a,add_assoc,←map_add] at p
  exact displacementInjective (add_left_cancel p.symm)

theorem zero : character u 0 = 0 := by
  change character u (0,0) = _
  rw [agree,map_zero]

def row (L : LatticeMap) : Extension (KSDeck.frame L t) where
  D a z := KSDeck.step L (input t z,character u a)
  analytic := by
    intro a
    apply KSDeck.observed
    change ContDiff ℂ ω (fun z => op (L.pull (character u a) (input t z)))
    unfold LatticeMap.pull
    exact (stepAnalytic (L.indices (character u a))).comp (L.matrix.contDiff.comp (KSDeck.entire t))
  unit := by
    intro z
    change L.pull (character u 0) (input t z) = 1
    rw [zero,L.pullZero]
  add := by
    intro a b z
    change L.pull (character u (a+b)) (input t z) =
      L.pull (character u b) (input t (shift a z)) * L.pull (character u a) (input t z)
    rw [law,add_comm (character u a),value]
    exact L.pullPlus _ _ _
  tangent := by
    intro a z
    change KSDeck.step L (input t z,character u (0,a)) =
      KSDeck.step L (input t z,KSDeck.charge t a)
    rw [agree]

variable (L : LatticeMap)

def pairOf {r s : Slot} (a : marked r) (b : marked s) :
    Lift (KSDeck.two L r s) := Extension.pair (row a L) (row b L)

def fourOf {r s t u : Slot} (a : marked r) (b : marked s) (c : marked t) (d : marked u) :
    Lift (KSDeck.four L r s t u) :=
  (Extension.pair ((row a L).cross (row b L)) ((row c L).cross (row d L))).conjugate
    KSCov.Change.flatten

variable {v : KSLocal.Chart Slot} (h : Admissible v)

def incoming (i : Bool) : Lift (KSDeck.incoming L v i) := by
  cases i
  · exact pairOf L h.x h.a
  exact pairOf L h.w h.b

def outgoing (i : Bool) : Lift (KSDeck.outgoing L v i) := by
  cases i
  · exact pairOf L h.x h.b
  exact pairOf L h.w h.a

def ambient (i : Bool) : Lift (KSDeck.ambient L v i) := by
  cases i
  · exact fourOf L h.x h.w h.a h.b
  exact fourOf L h.c h.d h.y h.z

def between (i j : Bool) : Lift (KSDeck.between L v i j) :=
  Lift.hom (incoming L h i) (outgoing L h j)

def pairing (i : Bool) : Lift (KSDeck.pairing L v i) :=
  Lift.hom (ambient L h i) Lift.constant

end
end KSPlane