import SecondPoleLinkPeakDirectionEquations
import FirstPoleTiedRead
import FirstPeakInteger
import FirstResidue193

/- For the affine chart use the table of system 193 in the order
d,x,f,u,t,s,c,r,g,w,b. Each rational equation is multiplied by 2592,
which both clears all denominators and agrees with 81 modulo 31.
Only the first eleven archived rows occur in this comparison. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

def codes (i : Fin 11) : Codes :=
  (equations i).map fun x => (x.1, (2592*x.2).num)

def polys (i : Fin 11) : List Term := (codes i).map decode

def weight (i : Fin 11) : ℕ := if i.val<7 then 0 else 1

def ε (i : Fin 11) : ℕ := if i=1 ∨ i=5 ∨ i=8 then 0 else 1

def isLinear (i : Fin 11) (t : Term) :=
  decide (t.e 7+t.e 8+t.e 9+t.e 10=ε i)

def slots : Fin 11→Fin (11+2) := ![2,3,4,6,5,7,8,11,12,10,9]

def archive := TransferWide.Reduction.Case193.orig.take 11

theorem count : archive.length=11 := by decide +kernel

def numeral (i : Fin 11) : ℕ := archive[i.val]'(by rw [count]; exact i.isLt)

def datum (i : Fin 11) := TransferWide.unpackSPoly 2502 (numeral i)

def test (i : Fin 11) : Bool :=
  decide (scaleRat 2592 (equations i)=GeometricMass.Peak.Integer.rat (codes i)) &&
    (codes i).all (fun t => decide (t.1<64^11)) &&
    (polys i).all (isLinear i) &&
    Balanced.digitCheck (n:=11) slots (polys i) &&
    decide (Balanced.packedRow (n:=11) slots (polys i)=Ninth.scaledArchive (datum i))

def reordered {K : Type} (x : Fin 11→K) : ℕ→K
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 4
  | 4 => x 3
  | 5 => x 5
  | 6 => x 6
  | 7 => x 10
  | 8 => x 9
  | 9 => x 7
  | _ => x 8

theorem point_permute {K : Type} [CommRing K] (x : Fin 11→K) :
    Ninth.chartVal (n:=11) (reordered x) ∘ slots=x := by
  funext i
  fin_cases i <;> rfl

variable {A : Type} [CommRing A]

theorem wide_key (x : ℕ→A) : ∀ n j m,
    TransferWide.evalMKey x n j m=evalMKey x n j m
  | 0,_,_ => rfl
  | n+1,j,m => by rw [TransferWide.evalMKey,evalMKey,wide_key x n]

theorem wide_row (x : ℕ→A) : ∀ t, TransferWide.evalSPoly 11 x t=evalSPoly 11 x t
  | [] => rfl
  | (m,a)::t => by rw [TransferWide.evalSPoly,evalSPoly,wide_key,wide_row x t]

theorem scaled_eval [Algebra ℚ A] (x : ℕ→A) : ∀ q : Codes,
    q.all (fun t=>decide (t.1<64^11))=true →
    evalR 42 x (GeometricMass.Peak.Integer.rat q)=evalTerms (q.map decode) (fun i=>x i.val)
  | [],_ => by simp [GeometricMass.Peak.Integer.rat,evalTerms,evalR]
  | (k,c)::q,h => by
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [GeometricMass.Peak.Integer.rat,evalR,scaled_eval x q h.2,map_intCast,
      key_prod x 11 0 k h.1]
    simp only [evalTerms,List.map_cons,List.sum_cons,termEval,decode,Nat.zero_add]

theorem scaled_degree (t : Term) :
    weightedNatDegree weight t.e=t.e 7+t.e 8+t.e 9+t.e 10 := by
  simp only [weightedNatDegree,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 0*t.e 0+(0*t.e 1+(0*t.e 2+(0*t.e 3+(0*t.e 4+(0*t.e 5+
    (0*t.e 6+(1*t.e 7+(1*t.e 8+(1*t.e 9+(1*t.e 10+0))))))))))=_
  simp only [zero_mul,zero_add,one_mul,add_zero,add_assoc]

#print axioms codes
#print axioms polys
#print axioms weight
#print axioms ε
#print axioms isLinear
#print axioms slots
#print axioms archive
#print axioms count
#print axioms numeral
#print axioms datum
#print axioms test
#print axioms reordered
#print axioms point_permute
#print axioms wide_key
#print axioms wide_row
#print axioms scaled_eval
#print axioms scaled_degree
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
