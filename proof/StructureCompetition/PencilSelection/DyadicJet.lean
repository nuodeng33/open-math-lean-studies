module

public import Init

/-!
# Exact dyadic data for a scalar map in 43 parameters

ONE-DIRECTION.md §1. Keep the central value and every first-order row
as signed integers with a common dyadic denominator. Three natural
numbers will control function values, differences and the nonlinear
part of each difference on the parameter box.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
noncomputable section

def jetUnit : Nat := 2^224

def jetScale (k : Nat) : Int := (jetUnit:Int)^k

structure DyadicJet where
  weight : Nat
  center : Int
  row : Nat → Int
  mass : Nat
  slope : Nat
  curve : Nat

def jetNil : DyadicJet := ⟨0,0,fun _ => 0,0,0,0⟩

def jetOne : DyadicJet := ⟨0,1,fun _ => 0,1,0,0⟩

def jetHalf : DyadicJet := ⟨1,-((jetUnit/2:Nat):Int),fun _ => 0,1,0,0⟩

def jetParam (seed : List Int) (i : Nat) : DyadicJet :=
  ⟨1,seed[i]?.getD 0,fun k => if k=i then jetUnit else 0,1,1,0⟩

def jetAdd (x y : DyadicJet) : DyadicJet :=
  let w := max x.weight y.weight
  let p := jetScale (w-x.weight)
  let q := jetScale (w-y.weight)
  ⟨w,p*x.center+q*y.center,fun j => p*x.row j+q*y.row j,
    x.mass+y.mass,x.slope+y.slope,x.curve+y.curve⟩

def jetMul (x y : DyadicJet) : DyadicJet :=
  ⟨x.weight+y.weight,x.center*y.center,fun j => x.row j*y.center+x.center*y.row j,
    x.mass*y.mass,x.slope*y.mass+x.mass*y.slope,
    x.curve*y.mass+x.mass*y.curve+2*x.slope*y.slope⟩

abbrev JetPoly := List DyadicJet

def jetAt (p : JetPoly) (i : Nat) := p[i]?.getD jetNil

def jetPlus : JetPoly → JetPoly → JetPoly
  | [],q => q
  | p,[] => p
  | x::p,y::q => jetAdd x y :: jetPlus p q

def jetTimes (x : DyadicJet) (p : JetPoly) : JetPoly := p.map (jetMul x)

def jetProduct : JetPoly → JetPoly → JetPoly
  | [],_ => []
  | x::p,q => jetPlus (jetTimes x q) (jetNil::jetProduct p q)

def jetWeighted (a : Int) (x : DyadicJet) : DyadicJet :=
  ⟨x.weight+1,a*x.center,fun k => a*x.row k,
    2^26*x.mass,2^26*x.slope,2^26*x.curve⟩

def jetDot : List Int → JetPoly → DyadicJet
  | [],_ => jetNil
  | _::_,[] => jetNil
  | a::w,x::p => jetAdd (jetWeighted a x) (jetDot w p)

end
end StructureCompetition.PencilSelection
