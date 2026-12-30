import KSFullNetworkInner

namespace KSNetwork
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ PairFibre FourFibre)
open KSSeed (LatticeMap)
open KSPlane (admissible ambient)
open KSSpine (positive negative PB PM)
open KSPush (dual)
open KSSingle (move)
variable {L : LatticeMap} (X : KSSingle.Twelve L)

open KSSheet (fullIn fullOut fullAmbient)
open KSSpine (locations)
open KSLocal (Reflection)

theorem paths : products 4 5 (positive X) (direct L) := by
  obtain ⟨_,u,v,w⟩ := (KSSpine.twoSided X).1
  obtain ⟨x,y,z⟩ := KSFactors.products L
  refine ⟨fun p => opening 4 p _ _ (u p) (x p).1,?_,?_⟩
  · intro i j
    let k := Reflection.which i j
    exact crossing 4 5 k false i j _ _ _ _ _ (v i j)
      (locations i j).1.symm (locations i j).2 (fullIn L 4 k i) (fullOut L k 5 j) (y i j).1
  exact fun p => closing 4 5 p _ _ _ (w p) (fullAmbient L 4 5 p) (z p).1

theorem dualPaths : products 5 4 (negative X) (opposite L) := by
  obtain ⟨_,u,v,w⟩ := (KSSpine.twoSided X).2
  obtain ⟨x,y,z⟩ := KSFactors.products L
  refine ⟨fun p => opening 5 p _ _ (u p) (z p).2,?_,?_⟩
  · intro j i
    let k := Reflection.which i j
    exact crossing 5 4 k true j i _ _ _ _ _ (v i j)
      (locations i j).2.symm (locations i j).1
      (KSTransition.dual 5 k (fullOut L 5 k j))
      (KSTransition.dual k 4 (fullIn L k 4 i)) (y i j).2
  exact fun p => closing 5 4 p _ _ _ (w p)
    (KSTransition.dual 5 4 (fullAmbient L 5 4 p)) (x p).2

end
end KSNetwork