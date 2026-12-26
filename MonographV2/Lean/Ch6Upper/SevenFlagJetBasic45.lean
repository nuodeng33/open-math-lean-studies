module
public import Ch6Upper.SevenFlagModel45
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace MF25.SevenFlag
open MvPolynomial Matrix

/-- Exact forward formal derivatives, with integer values and no division.
Only the small generic polynomial evaluator is used; no external CAS is trusted. -/
structure FlagJet (R : Type*) where
  val : R
  der : R
  deriving DecidableEq

instance {R : Type*} [Zero R] : Zero (FlagJet R) := ⟨⟨0,0⟩⟩
instance {R : Type*} [Zero R] [One R] : One (FlagJet R) := ⟨⟨1,0⟩⟩
instance {R : Type*} [Add R] : Add (FlagJet R) := ⟨fun a b => ⟨a.val+b.val,a.der+b.der⟩⟩
instance {R : Type*} [Add R] [Mul R] : Mul (FlagJet R) := ⟨fun a b => ⟨a.val*b.val,a.der*b.val+a.val*b.der⟩⟩
instance {R : Type*} [Neg R] : Neg (FlagJet R) := ⟨fun a => ⟨-a.val,-a.der⟩⟩

def FlagJet.cast {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : FlagJet R) : FlagJet S :=
  ⟨φ a.val,φ a.der⟩

@[simp] theorem FlagJet.cast_zero {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    FlagJet.cast φ (0 : FlagJet R) = 0 := by
  change (⟨φ 0,φ 0⟩ : FlagJet S) = ⟨0,0⟩
  simp only [map_zero]
@[simp] theorem FlagJet.cast_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    FlagJet.cast φ (1 : FlagJet R) = 1 := by
  change (⟨φ 1,φ 0⟩ : FlagJet S) = ⟨1,0⟩
  simp only [map_one,map_zero]
@[simp] theorem FlagJet.cast_neg {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : FlagJet R) :
    FlagJet.cast φ (-a) = -(FlagJet.cast φ a) := by
  change (⟨φ (-a.val),φ (-a.der)⟩ : FlagJet S) = ⟨-φ a.val,-φ a.der⟩
  simp only [map_neg]
@[simp] theorem FlagJet.cast_add {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : FlagJet R) :
    FlagJet.cast φ (a+b) = FlagJet.cast φ a + FlagJet.cast φ b := by
  change (⟨φ (a.val+b.val),φ (a.der+b.der)⟩ : FlagJet S) = ⟨φ a.val+φ b.val,φ a.der+φ b.der⟩
  simp only [map_add]
@[simp] theorem FlagJet.cast_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : FlagJet R) :
    FlagJet.cast φ (a*b) = FlagJet.cast φ a * FlagJet.cast φ b := by
  change (⟨φ (a.val*b.val),φ (a.der*b.val+a.val*b.der)⟩ : FlagJet S) =
    ⟨φ a.val*φ b.val, φ a.der*φ b.val+φ a.val*φ b.der⟩
  simp only [map_mul,map_add]

def flagJetInput {R : Type*} [Zero R] [One R] (x : Fin 45 → R) (j i : Fin 45) : FlagJet R :=
  ⟨x i, if i=j then 1 else 0⟩


end MF25.SevenFlag
