module

public import TensorFrontiers.TR19.Isolation.Gap

/-!
# Size witnesses for integer sign projection

The arithmetic bounds take natural numbers as inputs. The inductive
relation measures an expression for a multivariate polynomial, allowing
cancellation and different expressions for the same polynomial.
-/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

variable {ι : Type} {k l : ℕ} {p q : ZPoly ι}

inductive Cost {ι : Type} : ℕ → ZPoly ι → Prop
  | scalar {n : ℕ} (z : ℤ) (hz : z.natAbs ≤ n) : Cost n (z : ZPoly ι)
  | variableX {n : ℕ} (i : ι) : Cost n (MvPolynomial.X i)
  | add {n : ℕ} {f g : ZPoly ι} : Cost n f → Cost n g → Cost (n+1) (f + g)
  | sub {n : ℕ} {f g : ZPoly ι} : Cost n f → Cost n g → Cost (n+1) (f - g)
  | mul {n : ℕ} {f g : ZPoly ι} : Cost n f → Cost n g → Cost (n+1) (f * g)
  | mono {n m : ℕ} {f : ZPoly ι} : Cost n f → n ≤ m → Cost m f

theorem Cost.zero : Cost k (0 : ZPoly ι) := by
  simpa using (Cost.scalar (ι := ι) (n := k) 0 (by simp))

theorem Cost.one (h : 1 ≤ k) : Cost k (1 : ZPoly ι) := by
  simpa using (Cost.scalar (ι := ι) (n := k) 1 (by simpa))

theorem Cost.nat (n : ℕ) (h : n ≤ k) : Cost k (n : ZPoly ι) := by
  simpa using (Cost.scalar (ι := ι) (n := k) n (by simpa))

theorem Cost.sum {α : Type} {f : α → ZPoly ι} {S : Finset α}
    (h : ∀ i ∈ S, Cost k (f i)) : Cost (k + S.card) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Cost.zero (ι := ι) (k := k))
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, ← Nat.add_assoc]
    exact ((h _ (Finset.mem_insert_self _ _)).mono (Nat.le_add_right ..)).add
      (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

theorem Cost.prod {α : Type} {f : α → ZPoly ι} {S : Finset α}
    (hk : 1 ≤ k) (h : ∀ i ∈ S, Cost k (f i)) : Cost (k + S.card) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Cost.one (ι := ι) hk)
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, ← Nat.add_assoc]
    exact ((h _ (Finset.mem_insert_self _ _)).mono (Nat.le_add_right ..)).mul
      (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

def Family (b : ℕ) (S : Finset (ZPoly ι)) : Prop :=
  S.card ≤ b ∧ ∀ p ∈ S, Cost b p

def Lifted (b : ℕ) (p : (ZPoly ι)[X]) : Prop :=
  p.natDegree ≤ b ∧ ∀ i : ℕ, Cost b (p.coeff i)

def Rows (b : ℕ) (S : Finset (ZPoly ι)[X]) : Prop :=
  S.card ≤ b ∧ ∀ p ∈ S, Lifted b p

def Box (b : ℕ) (p : ℤ[X]) : Prop :=
  p.natDegree ≤ b ∧ ∀ i : ℕ, (p.coeff i).natAbs ≤ b

theorem Lifted.mono {u : (ZPoly ι)[X]} (h : Lifted k u) (hle : k ≤ l) :
    Lifted l u :=
  ⟨h.1.trans hle, fun i => (h.2 i).mono hle⟩

theorem Box.mono {u : ℤ[X]} (h : Box k u) (hle : k ≤ l) : Box l u :=
  ⟨h.1.trans hle, fun i => (h.2 i).trans hle⟩

theorem Family.mono {S : Finset (ZPoly ι)} (h : Family k S) (hle : k ≤ l) : Family l S :=
  ⟨h.1.trans hle, fun i hi => (h.2 i hi).mono hle⟩

theorem Rows.mono {S : Finset (ZPoly ι)[X]} (h : Rows k S) (hle : k ≤ l) : Rows l S :=
  ⟨h.1.trans hle, fun i hi => (h.2 i hi).mono hle⟩

end TensorFrontiers.TR19.Effective
