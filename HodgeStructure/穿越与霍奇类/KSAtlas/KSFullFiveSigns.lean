import KSFullFiveRows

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

omit [Module ℂ Y] in
theorem vanishes (a : KSPairs.witnessed s t L) : cancels s t L z flip := by
  obtain ⟨_,u,v,w⟩ := a
  refine ⟨?_,?_,?_⟩
  · exact cancelStart (r z) (fun _ => defaultD Y) flip
      (fun i => L.a i z) (fun p i => L.b p i z) (fun p => (u p).1 z)
  · exact cancelMiddle (fun i => KSRidge.left X i z) (fun j => KSRidge.right s t Z j z)
      flip (fun p i => L.b p i z) (fun j p => L.c p j z) (fun j i => (v i j).1 z)
  exact cancelEnd (fun _ => defaultD Y) (last s t z) flip
    (fun j p => L.c p j z) (fun j => L.d j z) (fun p => (w p).1 z)

def valid :=
  KSPairs.live s t L ∧
    (∀ z, controls s t L z flip ∧ cancels s t L z flip) ∧
    ∀ (z : V) (i j : Bool) (u : KSRidge.R) (b : KSRidge.B X)
        (m : KSRidge.P Y) (c : KSRidge.C Z) (v : KSRidge.R'),
      r z (r z u)=0 ∧ KSRidge.left X i z (KSRidge.left X i z b)=0 ∧
      defaultD Y (defaultD Y m)=0 ∧ KSRidge.right s t Z j z (KSRidge.right s t Z j z c)=0 ∧
      last s t z (last s t z v)=0

omit [Module ℂ Y] in
theorem applies (h : KSPairs.witnessed s t L) : valid s t L flip :=
  ⟨KSPairs.alive s t L h,fun y => ⟨degreeOne s t L y flip h.1,vanishes s t L y flip h⟩,
    KSRidge.squares s t⟩

end
end KSFive