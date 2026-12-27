import SecondPoleLinkShiftFold
import SecondPoleLinkShiftTable

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
variable {E : Type} [Field E] [CharZero E]

/-- All remaining base-64 digits vanish once the integer is zero. -/
theorem disp_zero_suffix : ∀ n i, dispQuick n i 0=⟨1,0,0⟩
  | 0,_ => rfl
  | n+1,i => by simp [dispQuick,disp_zero_suffix n (i+1)]

def dispSparse : ℕ→ℕ→ℕ→DispKey
  | 0,_,_ => ⟨1,0,0⟩
  | n+1,i,k =>
    if k=0 then ⟨1,0,0⟩ else
    let q := dispVariable i
    let u := k%64
    let t := dispSparse n (i+1) (k/64)
    if u=0 then ⟨t.c,t.l,64*t.key⟩ else
      ⟨q.c^u*t.c,q.l*u+t.l,q.key*u+64*t.key⟩

theorem disp_sparse : ∀ n i k, dispSparse n i k=dispQuick n i k
  | 0,_,_ => rfl
  | n+1,i,k => by
    by_cases h : k=0
    · subst k
      rw [disp_zero_suffix,dispSparse,ite_eq_left rfl]
    simp only [dispSparse,h,ite_false,dispQuick,disp_sparse n (i+1) (k/64)]

def dispSparseCheck : RP→Bool
  | [] => true
  | (m,_)::p => dispKeyValid (dispSparse 41 0 m) && dispSparseCheck p

def dispSparseBody : RP→RP
  | [] => []
  | (m,a)::p =>
    let z := dispSparse 41 0 m
    if a*z.c=0 then dispSparseBody p else (z.key+z.l*64^8,a*z.c)::dispSparseBody p

theorem disp_sparse_eq : ∀ p : RP, dispSparseCheck p=dispValid p ∧ dispSparseBody p=dispBody p
  | [] => ⟨rfl,rfl⟩
  | (m,a)::p => by
    obtain ⟨u,v⟩ := disp_sparse_eq p
    simp only [dispSparseCheck,dispValid,dispSparseBody,dispBody,disp_sparse,u,v,and_self]

theorem disp_sparse_both :
    dispSparseCheck biProjectedRow6=true ∧ dispMerge 11 (dispSparseBody biProjectedRow6)=dispList6 := by
  decide +kernel

theorem disp_valid_6 : dispValid biProjectedRow6=true :=
  (disp_sparse_eq biProjectedRow6).1.symm.trans disp_sparse_both.1

theorem disp_norm_6 : dispFold biProjectedRow6=dispList6 :=
  (congrArg (dispMerge 11) (disp_sparse_eq biProjectedRow6).2.symm).trans disp_sparse_both.2

#print axioms disp_zero_suffix
#print axioms dispSparse
#print axioms disp_sparse
#print axioms dispSparseCheck
#print axioms dispSparseBody
#print axioms disp_sparse_eq
#print axioms disp_sparse_both

theorem disp_read_6 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow6=evalR 41 x dispList6 :=
  disp_fold_apply x biProjectedRow6 dispList6 disp_valid_6 disp_norm_6

#print axioms disp_valid_6
#print axioms disp_norm_6
#print axioms disp_read_6
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
