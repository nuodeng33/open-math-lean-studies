import KSFullThetaSection
import KSFullThetaEnd

namespace KSSeed
open KSTorus Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

def SimpleBundle (B : Core) : Prop :=
  ∀ f : ∀ x, EndFibre B x, analyticEnd B f → ∃ c : ℂ, ∀ x, ∀ v : B.Fiber x, f x v = c • v

theorem LatticeMap.simpleBundle (L : LatticeMap) : SimpleBundle L.bundle := by
  apply scalarSections (T:=L.pull)
  · exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  · exact ⟨L.pullZero,L.pullPlus,fun a => (stepAnalytic (L.indices a)).comp L.matrix.contDiff⟩
  exact fun _ h k => L.simple ⟨h,k⟩

theorem LatticeMap.simpleFinal (L : LatticeMap) : SimpleBundle L.finalBundle := by
  apply scalarSections (T:=L.twist)
  · exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  · exact ⟨L.twistZero,L.twistLaw,L.twistAnalytic⟩
  exact fun _ h k => L.twistSimple h k

theorem LatticeMap.noProjector (L : LatticeMap) (f : Surface → R2)
    (hc : holomorphic L.bundle f)
    (p : ∀ x, f x 0 0 = 0) (q : ∀ x, f x 1 1 = 1) : False := by
  have a : SimpleBundle L.bundle := L.simpleBundle
  obtain ⟨c,h⟩ := a (fun x => op (f x)) hc
  have m := congrFun (h 0 ![1,0]) 0
  have n := congrFun (h 0 ![0,1]) 1
  change (f 0 *ᵥ ![1,0]) 0 = c * ![(1:ℂ),0] 0 at m
  change (f 0 *ᵥ ![0,1]) 1 = c * ![0,(1:ℂ)] 1 at n
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,p,q] at m n
  exact zero_ne_one (m.trans n.symm)

theorem rankTwo (j : Bool) :
    let U := before j
    let L := mid j
    Isogeny P P Z ∧ Nat.card (induce Z).ker = 32 ∧
    (∀ x, induce Z (quotient x) = quotient (lambda x)) ∧
    SimpleBundle U.bundle ∧ SimpleBundle L.finalBundle ∧
    (∀ a x, (doubled L).pull a x = U.pull (indexLambda a) (lambda x)) ∧
    (∀ x, U.inversion (-x) * U.inversion x = 1) ∧
    (∀ a x, U.inversion (x+displacement a) * U.pull a x =
      U.pull (-a) (-x) * U.inversion x) ∧
    (∀ a x, (doubled L).inversion (x+displacement a) * L.twist a x =
       L.twist (-a) (-x) * (doubled L).inversion x) ∧
    (∀ a x, (L.twist a x).det = 1) ∧
    2*(D j).det=-2 ∧ degree (D j) = 1 ∧
    liftMatrixᴴ * D j * liftMatrix = (2:ℂ) • K j ∧ 2*(K j).det=-16 := by
  have k := seeds j
  exact ⟨actualIsogeny,thirtyTwo,lambdaOnCover,(before j).simpleBundle,(mid j).simpleFinal,
     pullAct j,(before j).reverseTwice,(before j).reversePull,(mid j).reverseTwist,
     k.2.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2.2.2.2.2⟩

end
end KSSeed