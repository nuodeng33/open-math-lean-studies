import FirstPoleProject
import Mathlib.Algebra.Polynomial.Reverse

/-! At an odd index of a reversed product, a first non-negligible
coefficient comes from one of the two endpoints of the convolution. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare Finset
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 23000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {u : Γ} {k : ℕ}

def early (v : Valuation K Γ) (u : Γ) (k : ℕ) (P : K[X]) : Prop :=
  ∀ i, i < k → i%2=1 → v (P.coeff i)<u

theorem tiny_sum {α : Type} (hu : 0 < u) (s : Finset α) (f : α → K)
    (hf : ∀ a ∈ s, v (f a)<u) : v (∑ a ∈ s, f a)<u := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,map_zero];exact hu
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v.map_add_lt (hf a (mem_insert_self ..)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem early_term {P Q : K[X]}
    (hp : ∀ i, v (P.coeff i) ≤ 1) (hq : ∀ i, v (Q.coeff i) ≤ 1)
    (ep : early v u k P) (eq : early v u k Q) {i j : ℕ} (hi : i < k) (hj : j < k)
    (hij : (i+j)%2=1) : v (P.coeff i * Q.coeff j)<u := by
  rw [map_mul]
  rcases (show i%2=1 ∨ j%2=1 by omega) with h|h
  · exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hq j)) (ep i hi h)
  · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hp i)) (eq j hj h)

theorem early_mul {P Q : K[X]} (hu : 0 < u)
    (hp : ∀ i, v (P.coeff i) ≤ 1) (hq : ∀ i, v (Q.coeff i) ≤ 1)
    (ep : early v u k P) (eq : early v u k Q) : early v u k (P*Q) := by
  intro i hi h
  rw [coeff_mul]
  apply tiny_sum hu
  intro a ha
  have hx : a.1+a.2=i := Finset.mem_antidiagonal.mp ha
  exact early_term hp hq ep eq (i:=a.1) (j:=a.2) (by omega) (by omega) (by omega)

theorem first_product {P Q : K[X]} (hu : 0 < u)
    (hp : ∀ i, v (P.coeff i) ≤ 1) (hq : ∀ i, v (Q.coeff i) ≤ 1)
    (ep : early v u k P) (eq : early v u k Q) (hk : k%2=1) :
    v ((P*Q).coeff k-P.coeff k*Q.coeff 0-P.coeff 0*Q.coeff k) < u := by
  let s := Finset.antidiagonal k
  let f := fun a : ℕ × ℕ => P.coeff a.1 * Q.coeff a.2
  have ha : (k,0) ∈ s := Finset.mem_antidiagonal.mpr (by simp)
  have hb : (0,k) ∈ s.erase (k,0) := Finset.mem_erase.mpr
    ⟨by intro he; have e : 0=k := congrArg Prod.fst he; omega,Finset.mem_antidiagonal.mpr (by simp)⟩
  have he : (P*Q).coeff k-P.coeff k*Q.coeff 0-P.coeff 0*Q.coeff k =
      ∑ a ∈ (s.erase (k,0)).erase (0,k),f a := by
    rw [coeff_mul]
    change (∑ a ∈ s,f a)-f (k,0)-f (0,k)=_
    rw [←Finset.sum_erase_add _ f ha,←Finset.sum_erase_add _ f hb]
    ring
  rw [he]
  apply tiny_sum hu
  rintro ⟨i,j⟩ h
  obtain ⟨ha,h⟩ := Finset.mem_erase.mp h
  obtain ⟨hb,h⟩ := Finset.mem_erase.mp h
  have hij : i+j=k := Finset.mem_antidiagonal.mp h
  have h₁ : i ≠ 0 := by
    intro e
    exact ha (Prod.ext e (show j = k by omega))
  have h₂ : j ≠ 0 := by
    intro e
    exact hb (Prod.ext (show i = k by omega) e)
  exact early_term hp hq ep eq (i:=i) (j:=j) (by omega) (by omega) (by omega)

theorem reflect_good {P : K[X]} (hp : (parityGrade v u).Good P)
    (n : ℕ) (hn : n%2=0) :
    (parityGrade v u).Good (Polynomial.reflect n P) := by
  intro i
  rw [coeff_reflect]
  refine ⟨(hp _).1,fun h => (hp _).2 ?_⟩
  by_cases hi : i≤n
  · rw [revAt_le hi]
    omega
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi)]
    exact h

#print axioms tiny_sum
#print axioms early_mul
#print axioms first_product
#print axioms reflect_good
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
