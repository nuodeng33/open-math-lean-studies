module

public import LogRank.SpreadCoset

/-! Entropy polarization for finite laws on a binary group. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

/-- Number of nats lost by adding two independent inputs. -/
def loss (p q : Law G) := H p + H q - H (plus p q)

structure Source (G I : Type) [Fintype G] [Fintype I] where
  law : Law I
  val : I → Law G

namespace Source

def avg (X : Source G I) := mix X.law X.val
def h (X : Source G I) := E X.law (fun i => H (X.val i))

def up (X : Source G I) : Source G (I × I) :=
  ⟨pair X.law X.law,fun ij => plus (X.val ij.1) (X.val ij.2)⟩

def down (X : Source G I) : Source G ((I × I) × G) :=
  ⟨draw (pair X.law X.law) (fun ij => plus (X.val ij.1) (X.val ij.2)),
    fun z => edge (X.val z.1.1) (X.val z.1.2) z.2⟩

def d (X : Source G I) := 2*X.h - X.up.h
def gap (X : Source G I) :=
  E X.law fun i => E X.law fun j => E X.law fun k => E X.law fun l =>
    Spread.gap (X.val i) (X.val j) (X.val k) (X.val l)

def self (X : Source G I) := E X.law fun i => R (X.val i) (X.val i)

end Source

end LogRank.Fork
