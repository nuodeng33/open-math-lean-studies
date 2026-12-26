import Table56Sieve
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget MF25.ChapterSix.PackedSupport MF25.ChapterSix.LowColumns MF25.ChapterSix.RealHistory
def coeffSort (m : Multiset Nat) : List Nat :=
  Quot.liftOn m (List.insertionSort (·≤·)) (fun x y h => by
    rw [← List.mergeSort_eq_insertionSort (·≤·), ←List.mergeSort_eq_insertionSort (·≤·)]
    exact congrArg (fun v : Multiset ℕ => v.sort (·≤·)) (Quot.sound h))
theorem sortK (m : Multiset Nat) : coeffSort m=m.sort := by
  induction m using Quot.ind with
  | _ l => exact (List.mergeSort_eq_insertionSort (·≤·) l).symm
def firstK (D : Finset ℕ) (a b : ℕ) :=
  coeffSort (D.val+(pairRows D a b).val.map pairSum)
def secondK (D : Finset ℕ) (a b : ℕ) := 0::1::coeffSort ((allPairs D a b).val.map pairSum)
theorem fK (D a b) : firstK D a b=first D a b := sortK _
theorem sK (D a b) : secondK D a b=second D a b := by simp only [secondK,second,sortK]
def fee56K (D : Finset ℕ) (a b z : ℕ) :=
  finalFee (firstK D a b) (secondK D a b) (D.card+1+(highRows D a b z).card) (best D a b z z)
def cashK : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => cashK l + fee56K (gatePivots l) a b z
theorem cashK_eq : ∀ l, cashK l=cash l
  | [] => rfl
  | (a,b,z)::l => by simp only [cashK,cash,fee56K,fee56,cashK_eq l,fK,sK]
def gpK : GateWord → Bool
  | [] => true
  | (a,b,z)::l => decide (candidate (secondK (gatePivots l) a b) z) && gpK l
theorem gpK_eq : ∀ l, gpK l=gatesPossible l
  | [] => rfl
  | (a,b,z)::l => by simp only [gpK,gatesPossible,gpK_eq l,sK]
def lastK : GateWord → Prop
  | (A,B,_)::(_,_,z)::l => A<z → B<z →
       57≤cashK l+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22)
  | _ => True
instance (l : GateWord) : Decidable (lastK l) := by cases l with
  | nil => exact isTrue trivial
  | cons g l =>
    cases l with
    | nil => exact isTrue trivial
    | cons j l => rcases g with ⟨a,b,z⟩;rcases j with ⟨x,y,w⟩;unfold lastK;infer_instance
theorem lastK_eq : ∀ l, lastK l=lastBound l
  | [] => rfl
  | [_] => rfl
  | (_,_,_)::(_,_,_)::l => by simp only [lastK,lastBound,cashK_eq]
def endK (S : Finset GateWord) (l : GateWord) : Prop :=
  l∈S ∨ ¬(56∈gatePivots l ∧ 57≤gateSpent l+((gatePivots l).filter fun i=>i≤56).card ∧
    gpK l=true ∧ lastK l ∧ 57≤cashK l+((gatePivots l).filter fun i=>i≤56).card)
instance (S : Finset GateWord) (l : GateWord) : Decidable (endK S l) := by unfold endK;infer_instance
theorem endK_eq (S l) : endK S l=endOK S l := by simp only [endK,endOK,gpK_eq,lastK_eq,cashK_eq]
def sieveK (S : Finset GateWord) : ℕ → GateWord → Bool
  | 0,l => decide (endK S l)
  | r+1,l => decide (∀ a∈gatePivots l, ∀ b∈gatePivots l, 0<b → b≤a →
    ∀ z∈stepSet r (gatePivots l) a b, (r=0 → z≤56) →
    DropTest (gatePivots l) a b z → Room56 ((a,b,z)::l) r → sieveK S r ((a,b,z)::l)=true)
theorem sieveK_eq (S : Finset GateWord) : ∀ r l, sieveK S r l=sieve S r l
  | 0,l => by simp only [sieveK,sieve,endK_eq]
  | r+1,l => by simp only [sieveK,sieve,sieveK_eq S r]
#print axioms sieveK_eq
end MF25.ChapterSix.Table56
