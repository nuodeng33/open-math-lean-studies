import FirstPoleTiedPoleRel

/-! An integral normal form for each row. Repeated monomials are collected before any leading terms are selected. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 11000000

open Sparse (IP)

def align (t : Term) : Fin 15 → ℕ := ![t.e 0,t.e 1,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,t.e 7,t.e 8,t.e 9,t.e 10,0,0,0,0]
def pair (t : Term) : ℕ × ℤ := (Sparse.encode 15 (align t),t.c)
def table (l : List Term) : IP := Sparse.normalize (l.map pair)
def smallDigits (l : List Term) : Bool := l.all (fun t => decide (∀ i,align t i<64))

variable {K : Type} [CommRing K]

theorem compact_value (w : Fin 11 → K) (l : List Term) (h : smallDigits l=true) :
    Sparse.read (Sparse.vec 1 1 w) (table l)=evalTerms l w := by
  rw [table,Sparse.read_normalize,evalTerms]
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [smallDigits,List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.map_cons,List.sum_cons,pair,Sparse.read,ih h.2]
    have e : ∀ i,align t i<64 := of_decide_eq_true h.1
    rw [Sparse.eval_encode _ _ _ _ e]
    apply congrArg (· + (l.map (termEval w)).sum)
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
    change (t.c:K)*(w 0^(t.e 0)*(w 1^(t.e 1)*(w 2^(t.e 2)*(w 3^(t.e 3)*(w 4^(t.e 4)*(w 5^(t.e 5)*(w 6^(t.e 6)*(w 7^(t.e 7)*(w 8^(t.e 8)*(w 9^(t.e 9)*(w 10^(t.e 10)*((1:K)^(0)*((1:K)^(0)*((0:K)^(0)*((0:K)^(0)*(1))))))))))))))))=_
    rw [termEval_explicit]
    ring

theorem decode_value (w : Fin 11 → K) (l : IP)
    (h : l.all (fun p => decide (p.1<64^11))=true) :
    Sparse.read (Sparse.vec 1 1 w) l=evalTerms (l.map decode) w := by
  have key (m : ℕ) (hm : m<64^11) :
      TransferBase64.evalMKey (Sparse.vec 1 1 w) 15 0 m=
        ∏ i : Fin 11,w i^((decode (m,0)).e i) := by
    have main (x : ℕ → K) (n j k : ℕ) (b : k<64^n) :
        TransferBase64.evalMKey x (n+4) j k=
        ∏ i : Fin n,x (j+i.val)^(MF25.ReflectionSixthPacket.RatJet.digit64 k i.val) := by
      induction n generalizing j k with
      | zero =>
        have hz : k=0 := by rw [pow_zero] at b; omega
        simp [hz,TransferBase64.evalMKey_zero]
      | succ n ih =>
        have hd : k/64 < 64^n := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0<64),←pow_succ]
          exact b
        rw [show n+1+4=n+4+1 by omega,TransferBase64.evalMKey,ih (j+1) (k/64) hd,Fin.prod_univ_succ]
        simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,MF25.ReflectionSixthPacket.RatJet.digit64]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [show j+1+i.val=j+(i.val+1) by omega]
    rw [main _ 11 0 m hm]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.zero_add]
    fin_cases i <;> rfl
  unfold evalTerms
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨m,c⟩ := a
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [Sparse.read,key m (of_decide_eq_true h.1),ih h.2,List.map_cons,List.map_cons,List.sum_cons]
    rfl

def same (p : List Term) (l : IP) :=
  smallDigits p && decide (table p=l) && l.all (fun a => decide (a.1<64^11))

theorem same_zero {p : List Term} {l : IP} (cert : same p l=true)
    (w : Fin 11 → K) (e : evalTerms p w=0) : evalTerms (l.map decode) w=0 := by
  rw [same,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cert
  rw [←decode_value w l cert.2,←cert.1.2,compact_value w p cert.1.1,e]

#print axioms compact_value
#print axioms decode_value
#print axioms same_zero
end
end MultiplicationBudget.BReflection.Balanced.Blowup
