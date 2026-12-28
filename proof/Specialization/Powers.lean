module

public import Variations.Main
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule
open scoped Pointwise

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {M S T X Y : Submodule R K}

lemma times (left : S ≤ X) (right : T ≤ Y) : S*T ≤ X*Y :=
  Submodule.mul_le.mpr fun _ hs _ ht => mul_mem_mul (left hs) (right ht)

lemma smaller (h : S ≤ T) (n : ℕ) : S^n ≤ T^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact times ih h

lemma sum_below {ι : Type} (F : ι → Submodule R K) (A : Finset ι)
    (bound : ∀ i ∈ A, F i ≤ M) : ∑ i ∈ A, F i ≤ M := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact bot_le
  | @insert i A fresh ih =>
    rw [Finset.sum_insert fresh,Submodule.add_eq_sup]
    exact sup_le (bound _ (Finset.mem_insert_self ..))
      (ih (fun _ hit => bound _ (Finset.mem_insert_of_mem hit)))

lemma factor_small (n : ℕ) : (n:Submodule R K) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero];exact bot_le
  | succ n ih => rw [Nat.cast_succ,Submodule.add_eq_sup];exact sup_le ih le_rfl

def ReducedPower (M X S : Submodule R K) := ∃ n : ℕ, S^(n+1) ≤ X*M^n

lemma term {n a b : ℕ} (hs : S ≤ M) (ht : T ≤ M)
    (small : S^(n+1) ≤ X*M^n) (le : n < a) :
    S^a*T^b ≤ X*M^(a+b-1) := by
  have split : S^a ≤ X*M^(a-1) := by
    calc
      S^a = S^(n+1)*S^(a-(n+1)) := by rw [←pow_add,Nat.add_sub_of_le le]
      _ ≤ X*M^n*M^(a-(n+1)) := times small (smaller hs _)
      _ = X*M^(a-1) := by rw [mul_assoc,←pow_add,show n+(a-(n+1)) = a-1 by omega]
  refine (times split (smaller ht b)).trans_eq ?_
  rw [mul_assoc,←pow_add,show a-1+b = a+b-1 by omega]

lemma ReducedPower.join (hs : S ≤ M) (ht : T ≤ M)
    (x : ReducedPower M X S) (y : ReducedPower M X T) : ReducedPower M X (S ⊔ T) := by
  obtain ⟨m,hm⟩ := x
  obtain ⟨n,hn⟩ := y
  refine ⟨m+n,?_⟩
  rw [←Submodule.add_eq_sup,add_pow]
  apply sum_below
  intro i hi
  have lt := Finset.mem_range.mp hi
  have bound : S^i*T^(m+n+1-i) ≤ X*M^(m+n) := by
    rcases lt_or_ge m i with big|small
    · have := term (b := m+n+1-i) hs ht hm big
      rwa [show i+(m+n+1-i)-1 = m+n by omega] at this
    have := term (b := i) ht hs hn (show n < m+n+1-i by omega)
    rwa [show (m+n+1-i)+i-1 = m+n by omega,mul_comm] at this
  exact (times bound (factor_small _)).trans_eq (mul_one _)

lemma ReducedPower.single {x : K} {n : ℕ} (h : x^(n+1) ∈ X*M^n) :
    ReducedPower M X (span R {x}) := by
  refine ⟨n,?_⟩
  rw [span_pow,Set.singleton_pow,span_singleton_le_iff_mem]
  exact h

end
end MultiplicationBudget.Specialization
