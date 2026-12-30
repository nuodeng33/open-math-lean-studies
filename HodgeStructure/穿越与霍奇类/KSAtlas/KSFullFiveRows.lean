import KSFullFiveConclude

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRidge (Diagram r last)
open KSBlock (defaultD)
open KSDeck (V)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6) (L : Diagram X Y Z) (z : V) (flip : Bool)

def α := pair (L.a false z) (-L.a true z)
def β := (sign flip).comp (table (fun p i => L.b p i z))
def γ := (table (fun j p => L.c p j z)).comp (sign (!flip))
def δ := line (L.d false z) (-L.d true z)

def controls :=
  signed (r z) (both (fun i => KSRidge.left X i z)) (α L z) ∧
  signed (both (fun i => KSRidge.left X i z)) (both (fun _ => defaultD Y)) (β L z flip) ∧
  signed (both (fun _ => defaultD Y)) (both (fun j => KSRidge.right s t Z j z)) (γ L z flip) ∧
  signed (both (fun j => KSRidge.right s t Z j z)) (last s t z) (δ L z)

def cancels :=
  KSLane.null (r z) (both (fun _ => defaultD Y)) ((β L z flip).comp (α L z)) ∧
  KSLane.null (both (fun i => KSRidge.left X i z)) (both (fun j => KSRidge.right s t Z j z))
    ((γ L z flip).comp (β L z flip)) ∧
  KSLane.null (both (fun _ => defaultD Y)) (last s t z) ((δ L z).comp (γ L z flip))

omit [Module ℂ Y] in
theorem degreeOne (a : Diagram.maps s t L) : controls s t L z flip := by
  obtain ⟨u,v,w,e⟩ := a
  refine ⟨pairOdd _ _ (u false z) (minus _ _ (u true z)),?_,?_,
    lineOdd _ _ (e false z) (minus _ _ (e true z))⟩
  · exact KSPorts.after
      (tableOdd (fun i => KSRidge.left X i z) (fun _ => defaultD Y)
        (F:=fun p i => L.b p i z) (fun p i => v p i z))
      (signChain _ _)
  exact KSPorts.before (signChain _ _)
    (tableOdd (fun _ => defaultD Y) (fun j => KSRidge.right s t Z j z)
      (F:=fun j p => L.c p j z) (fun j p => w p j z))

end
end KSFive