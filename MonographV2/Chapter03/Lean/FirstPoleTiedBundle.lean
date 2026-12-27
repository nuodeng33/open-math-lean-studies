import FirstPoleTiedTable
import FirstPoleTiedModel

/-! Relate every cleared term to the actual pair of Euclidean divisions for a centered target X^32. No coordinate is assumed to be invertible. -/
namespace MultiplicationBudget.BReflection.Balanced
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 36000000
set_option maxRecDepth 48000


open Polynomial BRowBridge

def cr (i : Fin 11) : Expr :=
  ![J 7,J 6,J 5,J 3,R 11,R 10,R 9,R 7,R 6,R 5,R 3] i

theorem expand_check (i : Fin 11) :
    Expr.agrees 0 (num 81*cr i) (.lit ((raw i).map asRat))=true := by
  fin_cases i <;> decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem read_row (x : ℕ → K) (h : x 0^(0+1)=0) (i : Fin 11) :
    (cr i).read x=rows (X^32) (data x) i := by
  rw [←target x]
  fin_cases i
  · exact J_eq x h 7
  · exact J_eq x h 6
  · exact J_eq x h 5
  · exact J_eq x h 3
  · exact R_eq x h 11
  · exact R_eq x h 10
  · exact R_eq x h 9
  · exact R_eq x h 7
  · exact R_eq x h 6
  · exact R_eq x h 5
  · exact R_eq x h 3

def vector (w : RowInput K) : Fin 11 → K :=
  ![w.a,w.b,w.d,w.f,w.g,w.x,w.t,w.u,w.c,w.s,w.r]

theorem decode_vector (w : RowInput K) : data (words (vector w))=w := by
  unfold data Ast Bst Dst Fst Gst Xst Tst Ust Cst Sst Rst
  rw [read_entry _ 0 (by decide)]
  rw [read_entry _ 1 (by decide)]
  rw [read_entry _ 2 (by decide)]
  rw [read_entry _ 3 (by decide)]
  rw [read_entry _ 4 (by decide)]
  rw [read_entry _ 5 (by decide)]
  rw [read_entry _ 6 (by decide)]
  rw [read_entry _ 7 (by decide)]
  rw [read_entry _ 8 (by decide)]
  rw [read_entry _ 9 (by decide)]
  rw [read_entry _ 10 (by decide)]
  rfl

theorem rows_integer (w : RowInput K) (i : Fin 11) :
    evalTerms (terms i) (vector w)=81*rows (X^32) w i := by
  let x := words (vector w)
  have h : x 0^(0+1)=0 := by change (0:K)^(0+1)=0; simp
  have eq := Expr.eq_of_agrees x h (expand_check i)
  rw [Expr.read_mul,num_read,map_ofNat,read_row x h,show data x=w from decode_vector w] at eq
  exact (code_values (vector w) (raw i) (code_bound i)).symm.trans eq.symm

theorem monomial_rows (w : RowInput K) (h : rows (X^32) w=0) :
    ∀ i,evalTerms (terms i) (vector w)=0 := by
  intro i
  rw [rows_integer,h,Pi.zero_apply,mul_zero]

#print axioms expand_check
#print axioms read_row
#print axioms decode_vector
#print axioms rows_integer
#print axioms monomial_rows
end
end MultiplicationBudget.BReflection.Balanced
