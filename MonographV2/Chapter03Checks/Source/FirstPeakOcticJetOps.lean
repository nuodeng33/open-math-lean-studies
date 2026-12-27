import SixthBranchExpressions
import FirstPeakOcticStrict
import Mathlib.RingTheory.Valuation.Basic
import FirstPeakOcticJetTable

/-! Scalar words for the full fourth-order octic table. The free coordinates are left inside the coefficient. A strict support test on the remaining letters suffices at every integral choice of the free coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

abbrev Terms := List (List ℕ × RP)
def mark (i k : ℕ) := Expr.lit (atom i k)
def factor := mark 18 0
def nilE := Expr.lit []
def letter : ℕ → Expr
  | 1 => mark 0 1
  | 2 => factor*mark 1 1
  | 3 => mark 2 1
  | 4 => factor*mark 3 1
  | 5 => mark 4 0
  | 6 => mark 5 0
  | 7 => mark 6 0
  | 8 => mark 7 0
  | 9 => mark 8 1
  | 10 => factor*mark 9 1
  | 11 => mark 10 1
  | 12 => factor*mark 11 1
  | 13 => factor*mark 12 2
  | 14 => mark 13 2
  | 15 => factor*mark 14 3
  | 16 => mark 15 3
  | 17 => factor*mark 16 4
  | 18 => mark 17 4
  | _ => nilE

def word : List ℕ → Expr
  | [] => num 1
  | i::l => letter i*word l

def sumTerms : Terms → Expr
  | [] => nilE
  | (l,q)::r => word l*Expr.lit q+sumTerms r

def strict (k : Rates.Kind) (t : Terms) :=
  t.all fun y => Rates.test (Rates.weight y.1) k

variable {A : Type} [CommRing A] [Algebra ℚ A] (x : ℕ → A)
def inputAt (j : ℕ) := (letter j).read x

theorem word_read : ∀ l, (word l).read x=Rates.product (inputAt x) l
  | [] => by rw [word,num_read,map_one,Rates.product]
  | i::l => by rw [word,Expr.read_mul,word_read l,Rates.product];rfl

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {U V Y W : Γ}
    {K : Type} [Field K] (φ : A →+* K) (v : Valuation K Γ)

theorem small_terms (d : Rates.Frame U V Y W) (b : ∀ z, v (φ z)≤1)
    (w : ∀ i, v (φ (inputAt x i))≤Rates.Weight.value U V Y W (Rates.tag i))
    (k : Rates.Kind) : ∀ l, strict k l=true →
    v (φ ((sumTerms l).read x))<Rates.goal U V k
  | [],_ => by
    change v (φ 0)<_
    rw [map_zero,map_zero]
    cases k
    · exact d.up
    · exact d.vp
    exact mul_pos d.up d.vp
  | (t,q)::r,h => by
    change (Rates.test (Rates.weight t) k && strict k r)=true at h
    rw [Bool.and_eq_true] at h
    rw [sumTerms,Expr.read_add,Expr.read_mul,word_read,map_add,map_mul]
    refine v.map_add_lt ?_ (small_terms d b w k r h.2)
    rw [map_mul]
    let f : A →* Γ := v.toMonoidWithZeroHom.toMonoidHom.comp φ.toMonoidHom
    have a := Rates.product_le f (inputAt x) w t
    exact (mul_le_of_le_one_right zero_le (b _)).trans_lt
      (a.trans_lt (Rates.below d h.1))

#print axioms word_read
#print axioms small_terms
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Extraction of both independent displacements, the constant shift, and the ordered row corrections after the five divisions. The low labels are explicitly kept. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 80000

def Ast := letter 1+num (3/8)*letter 11
def Bst := letter 2+num (3/8)*letter 12
def Gst := letter 4
def Xst := letter 5
def Tst := letter 6
def Ust := letter 7
def Cst := letter 8
def Sst := letter 9
def Rst := letter 10

def low (i : ℕ) := mark (19+i) ((32-i)/2)
def Yst (i : ℕ) :=
  if i<23 then (if i%2=0 then low i else factor*low i)
  else match i with
    | 23 => letter 17
    | 24 => letter 18
    | 25 => letter 15
    | 26 => letter 16
    | 27 => letter 13+num (7/8)*letter 11*letter 12
    | 28 => letter 14
    | 29 => letter 12
    | 30 => letter 11
    | 32 => num 1
    | _ => nilE
def P (j : ℕ) := Expr.lit (diff 4 M T V j)
def L (j : ℕ) := Expr.lit (diff 4 T V W j)
def Z (j : ℕ) := Expr.lit (diff 4 Y D Q j)
def J (j : ℕ) := Expr.lit (diff 4 Q B H j)
def R (i : ℕ) := Z i-Z 8*slot B i
def Dst (i : ℕ) := slot T i+Tst*slot W i+(if i=2 then Sst else nilE)+
    (if i=1 then Rst else nilE)+(if i=0 then Cst else nilE)
def Bslot (i : ℕ) := slot V i-(Xst*slot U i+(if i=0 then Ust else nilE))
def line (i j : Expr) := letter 12*i+letter 11*j

def eqn : ℕ → Expr
  | 0 => J 7
  | 1 => J 6
  | 2 => J 5
  | 3 => J 3-num (1/8)*line (J 6) (J 5)
  | 4 => R 11
  | 5 => R 10
  | 6 => R 9
  | 7 => R 7-num (1/4)*line (R 10) (R 9)
  | 8 => R 6
  | 9 => R 5
  | 10 => R 3-num (1/8)*line (R 6) (R 5)
  | _ => nilE

theorem yslots : (List.range 33).all (fun i => Expr.agrees 4 (slot Y i) (Yst i))=true :=
  by decide +kernel
theorem dslots : (List.range 13).all (fun i => Expr.agrees 4 (slot D i) (Dst i))=true :=
  by decide +kernel
theorem bslots : (List.range 9).all (fun i => Expr.agrees 4 (slot B i) (Bslot i))=true :=
  by decide +kernel

#print axioms yslots
#print axioms dslots
#print axioms bslots
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
