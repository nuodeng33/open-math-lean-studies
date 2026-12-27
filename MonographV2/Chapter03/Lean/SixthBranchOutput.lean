import SixthBranchReciprocal

/-! Read back the eleven entries of the actual transformed equations
from the quotient certificates. -/
namespace MF25.ReflectionSixthPacket.Source.Calc.Plan
open RatJet MultiplicationBudget MultiplicationBudget.BRowBridge Lift Polynomial
set_option maxHeartbeats 2100000
set_option maxRecDepth 30000

variable (a : Plan)

def J := a.L 3-slot a.W 2*root-slot a.W 1*num 1
def N := slot a.V 4*a.p-a.P 7

def H :=
  slot a.V 3-slot a.V 6*slot a.W 1-slot a.V 5*slot a.W 2+num 2*slot a.W 2*slot a.W 1

def proj (j : ℕ) := a.R j-a.R 8*slot a.V j
def ninth := a.proj 9-slot a.V 6*a.proj 11
def seventh :=
  a.proj 7-slot a.V 6*a.ninth-slot a.V 5*a.proj 10-slot a.V 4*a.proj 11

def output (i : Fin 11) : Expr :=
  match i.val with
  | 0 => a.J-a.e*a.N
  | 1 => a.H-a.e*a.p
  | 2 => num 1*a.rev 5-root*a.rev 6
  | 3 => num 1*(a.rev 3-slot a.W 2*a.rev 5-slot a.W 1*a.rev 6)-(a.J-a.p)*a.rev 6
  | 4 => a.proj 11
  | 5 => a.proj 10
  | 6 => a.ninth
  | 7 => a.seventh
  | 8 => a.proj 6
  | 9 => a.proj 5
  | _ => a.proj 3

structure Sound : Prop where
  base : a.Base
  slots : a.Slots
  corrections : a.Corrections
  quotients : a.Quotients

variable {a : Plan} {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A]
    (x : ℕ → A) (hn : x 0^(a.n+1)=0) (h : a.Sound)
include hn h

theorem read_J : a.J.read x=(a.view x).J := by
  rw [J,Expr.read_sub,Expr.read_sub,Expr.read_mul,Expr.read_mul,read_L x hn h.base,
    slot_read,slot_read,num_read,map_one (algebraMap ℚ A),Division.J,Division.k,Division.l,literal_W x hn h.base]
  rfl

theorem read_N : a.N.read x=(a.view x).N := by
  rw [N,Expr.read_sub,Expr.read_mul,read_P x hn h.base,slot_read,Division.N,literal_V x hn h.base]
  rfl

theorem read_H : a.H.read x=(a.view x).H := by
  simp only [H,Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,num_read,map_ofNat]
  change _=hOf (poly x a.Y) (poly x a.T)
  rw [hOf,highV x hn h.base,highW x hn h.base]

theorem read_proj (j : ℕ) : (a.proj j).read x=(a.view x).projected j := by
  simp only [proj,Expr.read_sub,Expr.read_mul,read_R x hn h.base h.corrections h.quotients,
    slot_read,Division.projected,literal_V x hn h.base]

theorem read_ninth : a.ninth.read x=(a.view x).ninth := by
  simp only [ninth,Expr.read_sub,Expr.read_mul,read_proj x hn h,slot_read,Division.ninth,
    Division.A,literal_V x hn h.base]

theorem read_seventh : a.seventh.read x=(a.view x).seventh := by
  simp only [seventh,Expr.read_sub,Expr.read_mul,read_proj x hn h,slot_read,read_ninth x hn h,
    Division.seventh,Division.A,Division.B,literal_V x hn h.base]

theorem read_output (i : Fin 11) : (a.output i).read x=actual a.b x i := by
  rw [actual_eq x hn h.base h.slots]
  change _=(a.view x).vector (a.e.read x) i
  have hp : a.p.read x=(a.view x).P := rfl
  have hf : (num 1).read x=(a.view x).F := by rw [num_read,map_one];rfl
  have hg : root.read x=(a.view x).G := rfl
  have r := read_rev x hn h.base h.corrections h.quotients
  fin_cases i
  · exact congrArg₂ (· - ·) (read_J x hn h) (congrArg (a.e.read x * ·) (read_N x hn h))
  · exact congrArg₂ (· - ·) (read_H x hn h) (congrArg (a.e.read x * ·) hp)
  · exact congrArg₂ (· - ·) (congrArg₂ (· * ·) hf (r 5)) (congrArg₂ (· * ·) hg (r 6))
  · have k : (slot a.W 2).read x=(a.view x).k := by
      rw [slot_read,Division.k,literal_W x hn h.base]
    have l : (slot a.W 1).read x=(a.view x).l := by
      rw [slot_read,Division.l,literal_W x hn h.base]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· * ·) hf (congrArg₂ (· - ·)
        (congrArg₂ (· - ·) (r 3) (congrArg₂ (· * ·) k (r 5))) (congrArg₂ (· * ·) l (r 6))))
      (congrArg₂ (· * ·) (congrArg₂ (· - ·) (read_J x hn h) hp) (r 6))
  · exact read_proj x hn h 11
  · exact read_proj x hn h 10
  · exact read_ninth x hn h
  · exact read_seventh x hn h
  · exact read_proj x hn h 6
  · exact read_proj x hn h 5
  · exact read_proj x hn h 3

#print axioms read_J
#print axioms read_N
#print axioms read_H
#print axioms read_output
end MF25.ReflectionSixthPacket.Source.Calc.Plan
