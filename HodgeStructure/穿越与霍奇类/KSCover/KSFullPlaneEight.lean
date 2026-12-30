import KSFullPlaneActual

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V I Sec Data plane downstairs reg)

def six (L : LatticeMap) :=
  (∀ i j : Bool,
    let k := Reflection.which i j
    let M := between L (admissible k) i j
    M.geometry ∧ M.outputs (KSDeck.via L (KSDeck.slots k) false i j)
      (KSDeck.via L (KSDeck.slots k) true i j)) ∧
  (∀ p : Bool,
    let M := ambient L (admissible 4) p
    M.geometry ∧ M.outputs (KSDeck.source L (KSDeck.slots 4) p false)
      (KSDeck.source L (KSDeck.slots 4) p true)) ∧
  (∀ p : Bool,
    let M := pairing L (admissible 5) p
    M.geometry ∧ M.outputs (KSDeck.target L (KSDeck.slots 5) p false)
      (KSDeck.target L (KSDeck.slots 5) p true))

theorem allEight (L : LatticeMap) : six L :=
  ⟨fun i j => Lift.descend _ ((KSDeck.routes L).1 i j),
   fun p => Lift.descend _ ((KSDeck.routes L).2.1 p),
   fun p => Lift.descend _ ((KSDeck.routes L).2.2 p)⟩

theorem all (j : Bool) :
    (∀ k x y, KSDeck.planeMap k x = KSDeck.planeMap k y ↔ ∃! a, shift a x = y) ∧
    (∀ k z, KSDeck.planeMap k z ∈ KSDeck.surface k ↔ ∃! m,
      (Lift.F m).1.val z = 0 ∧ (Lift.F m).2.val z = 0 ∧
      (Lift.G m).1.val z = 0 ∧ (Lift.G m).2.val z = 0) ∧ six (KSSeed.before j) :=
  ⟨torsor,Lift.locus,allEight _⟩

end
end KSPlane