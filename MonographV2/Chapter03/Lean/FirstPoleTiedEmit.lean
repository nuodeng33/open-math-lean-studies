import FirstPoleTiedRead
import FirstReduce019

/-! Compare all eleven archived rows after expanding a polynomial in either packed format. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 6800000

open Ninth (chartVal)

def mainInput : Prop := (1:TransferWide.System019.Cut.Poly) ∈ TransferWide.System019.Cut.ideal

theorem wide_key {K : Type} [CommRing K] (x : ℕ → K) : ∀ n i k,
    TransferWide.evalMKey x n i k=evalMKey x n i k
  | 0,_,_ => rfl
  | n+1,i,k => by rw [TransferWide.evalMKey,evalMKey,wide_key x n]

theorem wide_poly {K : Type} [CommRing K] (x : ℕ → K) (n : ℕ) : ∀ p,
    TransferWide.evalSPoly n x p=evalSPoly n x p
  | [] => rfl
  | (m,c)::p => by rw [TransferWide.evalSPoly,evalSPoly,wide_key,wide_poly x n p]

def readAt (decodeList : ℕ → List (ℕ × ℕ)) (rs : List ℕ) (i : Fin 11) :=
  decodeList (rs.getD i.val 0)

theorem all_rows {K : Type} [Field K] {n : ℕ} (x : ℕ → K)
    {rs : List ℕ} (count : rs.length=11) (decodeList : ℕ → List (ℕ × ℕ))
    (h : ∀ i,evalSPoly n x (readAt decodeList rs i)=0) :
    ∀ raw∈rs,evalSPoly n x (decodeList raw)=0 := by
  intro raw e
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp e
  rw [List.getElem_eq_getD 0]
  exact h ⟨i,by omega⟩

def compareRows {n : ℕ} (slot : Fin 11 → Fin (n+2)) (ts : List Term) (ps : List (ℕ × ℕ)) :=
  digitCheck slot ts && decide (packedRow slot ts=Ninth.scaledArchive ps)

theorem compare_sound {K : Type} [Field K] [CharP K 31] {n : ℕ} (slot : Fin 11 → Fin (n+2))
    (p : Fin 11 → List Term) (r : Fin 11 → List (ℕ × ℕ))
    (test : ∀ i,compareRows slot (p i) (r i)=true) (x : ℕ → K)
    (h : ∀ i,evalTerms (p i) (chartVal x ∘ slot)=0) :
    ∀ i,evalSPoly n x (r i)=0 := by
  intro i
  have ht := test i
  rw [compareRows,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact packed_archive_zero slot (p i) x (r i) ht.1 ht.2 (h i)

#print axioms mainInput
#print axioms wide_key
#print axioms wide_poly
#print axioms all_rows
#print axioms compare_sound
end
end MultiplicationBudget.BReflection.Balanced.Central
