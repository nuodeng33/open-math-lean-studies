module

public import StructureCompetition.PencilSelection.DyadicJet

/-!
# Coefficient operations for the one-direction family

ONE-DIRECTION.md §1. Input blocks are in the indicated order. The
coefficients of each intermediate polynomial are kept in ascending
degree. Every multiplication uses the entire convolution.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
noncomputable section

def jetL (z : Nat → DyadicJet) : JetPoly := [jetNil,z 0,jetHalf,jetNil,jetOne]

def jetH (z : Nat → DyadicJet) : JetPoly :=
  [jetNil,z 6,z 5,z 4,z 3,z 2,z 1,jetNil,jetOne]

def jetT (z : Nat → DyadicJet) := jetProduct (jetH z) (jetL z)

def jetU (z : Nat → DyadicJet) (j : Nat) :=
  jetPlus (jetTimes (z j) (jetH z)) [jetNil,z (j+3),z (j+2),jetNil,z (j+1)]

def jetV (z : Nat → DyadicJet) (j : Nat) :=
  jetPlus (jetPlus (jetTimes (z j) (jetT z)) (jetU z (j+1))) [z (j+5)]

def jetLow (z : Nat → DyadicJet) (j : Nat) : JetPoly :=
  [z (j+6),z (j+5),z (j+4),z (j+3),z (j+2),z (j+1),z j]

def jetA (z : Nat → DyadicJet) :=
  jetProduct (jetPlus (jetT z) (jetU z 7)) (jetPlus (jetT z) (jetU z 11))

def jetG (z : Nat → DyadicJet) :=
  jetPlus (jetProduct (jetPlus (jetPlus (jetT z) (jetTimes (z 15) (jetH z)))
    (jetLow z 16)) (jetH z)) (jetLow z 23)

def jetF (z : Nat → DyadicJet) :=
  jetPlus (jetPlus (jetA z) (jetTimes (z 30) (jetG z))) (jetV z 31)

def jetY (z : Nat → DyadicJet) :=
  jetPlus (jetProduct (jetF z) (jetG z)) (jetV z 37)

def slopeCheck (x : DyadicJet) (i k : Nat) : Bool :=
  let den := jetScale x.weight
  (x.row k - if k=i then den else 0).natAbs * 512 ≤ den.natAbs

def checkCount (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && checkCount p n

def checkJet (x : DyadicJet) (i : Nat) : Bool :=
  decide (x.center.natAbs*2^160 ≤ (jetScale x.weight).natAbs) &&
    decide (x.curve ≤ 2^90) && checkCount (slopeCheck x i) 43

def checkRow (seed w : List Int) (i : Nat) : Bool :=
  decide (w.length = 43) &&
    w.all (fun a => decide (a.natAbs ≤ jetUnit*2^26)) &&
    checkJet (jetDot w (jetY (jetParam seed))) i

end
end StructureCompetition.PencilSelection
