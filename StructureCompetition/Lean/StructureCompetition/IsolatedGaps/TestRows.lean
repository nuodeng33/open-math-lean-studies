module

public import StructureCompetition.IsolatedGaps.IntegerRows

/-! The four integer witnesses and the twelve true coefficient directions, with one formal completion when n is 32. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def paramA : Side → ℤ
  | .plus => 1
  | .minus => 2

def parU (l : Level) (σ : Side) : ℤ := (l.k:ℤ)+(l.k-1:ℤ)*(1+paramA σ)
def parD (l : Level) (σ : Side) : ℤ := -((l.k:ℤ)+1)-l.k*(1+paramA σ)
def parG (l : Level) (σ : Side) : ℤ := 1+(l.k-1:ℤ)*parD l σ+l.k

def listH (l : Level) (σ : Side) : Terms :=
  [(8,1),(6,parU l σ),(5,1),(3,parU l σ+1)]
def listL (l : Level) (σ : Side) : Terms :=
  [(4,1),(2,parD l σ),(1,-1)]
def listT (l : Level) (σ : Side) := termsProduct (listH l σ) (listL l σ)
def listD (l : Level) (σ : Side) :=
  (listT l σ ++ [(0,1),(1,1),(2,2),(4,1)]) ++ listH l σ
def listQ (l : Level) (σ : Side) : Terms :=
  [(l.degree,1),(l.degree-2,1),(l.degree-3,1),(l.degree-5,parG l σ),
    (11,1),(8,1),(2,1),(1,1)]

def listU (l : Level) (σ : Side) (i : ℕ) : Terms :=
  if i = 0 then [(0,1)] else if i = 1 then [(1,1)] else if i = 2 then [(2,1)]
  else if i = 3 then [(4,1)] else listH l σ

def listColumn (l : Level) (σ : Side) (i : ℕ) : Terms :=
  if i < 5 then listU l σ i
  else if i = 5 then termsProduct (listH l σ) (listT l σ)
  else if i < 11 then termsProduct (listQ l σ) (listU l σ (i-6))
  else if l = .six then [(11,1)] else termsProduct (listT l σ) (listT l σ)

def RowProof (l : Level) (σ : Side) (j : Fin 12) :=
  ∃ row : List ℤ, ∃ m : ℤ, m ≠ 0 ∧
    (∀ i : Fin 12, testTerms row (listColumn l σ i) = if i=j then m else 0) ∧
    ∀ i : Fin (l.degree+1), testTerms row (termsShift i 1 (listD l σ)) = 0

def Certified (l : Level) (σ : Side) := ∀ j : Fin 12, RowProof l σ j

def checkAll : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | n+1,p => p n && checkAll n p

lemma checkAll_ok {n : ℕ} {p : ℕ → Bool} (h : checkAll n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at h
    intro i
    rcases (show i.val = n ∨ i.val < n by omega) with hi|hi
    · rw [hi]; exact h.1
    exact ih h.2 ⟨i.val,hi⟩

def checkWeights (l : Level) (σ : Side) (j : ℕ) (m : ℤ) (row : List ℤ) :=
  decide (m ≠ 0) &&
    checkAll 12 (fun i => decide (testTerms row (listColumn l σ i) = if i=j then m else 0)) &&
    checkAll (l.degree+1) (fun i => decide (testTerms row (termsShift i 1 (listD l σ)) = 0))

theorem weight_valid {l : Level} {σ : Side} {j : Fin 12} (m : ℤ) (row : List ℤ)
    (h : checkWeights l σ j m row = true) : RowProof l σ j := by
  simp only [checkWeights,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨row,m,h.1.1,?_,fun i => of_decide_eq_true (checkAll_ok h.2 i)⟩
  intro i
  have he := of_decide_eq_true (checkAll_ok h.1.2 i)
  simpa only [Fin.val_inj] using he

end

end StructureCompetition.IsolatedGaps
