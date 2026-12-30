import KSFullHolGerms

namespace KSHol
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm KSLocal KSKoszul

def sample (i j : I) (a : Surface) : Keys :=
  ⟨fun x => a+quotient (x i,x j),by
    have t : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,Pair) ω (fun x : V => (x i,x j)) 0 :=
      (show ContDiff ℂ ω (fun x : V => (x i,x j)) by fun_prop).contMDiff.contMDiffAt
    exact contMDiffAt_const.add ((analyticQuotient _).comp 0 t)⟩

def spectatorA (a : Surface) := sample 4 5 a
def spectatorB (b : Surface) := sample 6 7 b

theorem sampleAt (i j : I) (a : Surface) : (sample i j a).val 0 = a := by
  change a+quotient ((0,0):Pair) = a
  rw [show ((0,0):Pair)=0 from rfl,map_zero,add_zero]

def source (j : Bool) := KSHol.actual (KSSeed.before j)

theorem all (j : Bool) (a b : Surface) (U : Type*) [Nonempty U] :
  let L := source j
  let s := spectatorA a
  let t := spectatorB b
  (∀ i k : Bool,
    let w := (KSLocal.Chart.transverse (Reflection.which i k)).symm ⟨0,0,s,t⟩
    realizes U (domain.mixed (Fin 2)) (L.via w false i k) (L.via w true i k)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    realizes U (domain.source (Fin 2)) (L.source w p false) (L.source w p true)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    realizes U (domain.target (Fin 2)) (L.target w p false) (L.target w p true)) :=
  allEight _ U 0 _ _

theorem legs (j : Bool) (a b : Surface) (p i : Bool) :
    let L := source j
    let s := spectatorA a
    let t := spectatorB b
    let v := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    let u := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    let z := if i then g else f
    (¬ nullOne R (product f g) (D z) (L.startLeg v i) ∧
     ¬ nullOne R (D z) (fun _ => 0) (fun x => L.enter v p i (x 0))) ∧
    (¬ nullOne R (fun _ => 0) (D z) (fun x => bottom (L.leave u p i x)) ∧
     ¬ nullOne R (D z) (product f g) (KSLocal.Reflection.endLeg (I:=Fin 2) (R:=R) i)) :=
  allLegs _ 0 _ _ p i

end
end KSHol