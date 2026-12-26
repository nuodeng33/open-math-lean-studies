import FirstPoleTower
import Mathlib.LinearAlgebra.Dimension.Domain

/-! A transitive family of conjugates over one chosen place.
The comparison uses all lifts of each middle prime and cancels a
nonzero degree only in the natural numbers, before taking parity. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

section
variable (G : Type) [Group G]
    {X Ω : Type} [Fintype X] [Fintype Ω]
    [MulAction G X] [MulAction.IsPretransitive G X]
    [MulAction G Ω] [MulAction.IsPretransitive G Ω]

theorem count_both (μ : Ω → ℕ) (w : X → Ω → ℕ)
    (fixed : ∀ g : G, ∀ P, μ (g • P) = μ P)
    (eqv : ∀ g : G, ∀ x P, w (g • x) (g • P) = w x P) (x₀ : X) (P₀ : Ω) :
    (∑ P, μ P) * (∑ x, w x P₀) = Fintype.card X * (∑ P, w x₀ P * μ P) := by
  have columns (P : Ω) : (∑ x, w x P) = ∑ x, w x P₀ := by
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G P₀ P
    rw [← Equiv.sum_comp (MulAction.toPerm g) (fun x => w x (g • P₀))]
    exact Finset.sum_congr rfl fun x _ => eqv g x P₀
  have rows (x : X) : (∑ P, w x P * μ P) = ∑ P, w x₀ P * μ P := by
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x₀ x
    rw [← Equiv.sum_comp (MulAction.toPerm g) (fun P => w (g • x₀) P * μ P)]
    refine Finset.sum_congr rfl fun P _ => ?_
    exact congrArg₂ (· * ·) (eqv g x₀ P) (fixed g P)
  calc
    _ = ∑ P, ∑ x, w x P * μ P := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_mul,columns P,mul_comm]
    _ = ∑ _x : X, ∑ P, w x₀ P * μ P := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => rows x
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
end

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [IsDomain A] [IsDomain B] [IsDomain C] [Algebra.IsAlgebraic A B]
    [Module.Finite A C] [Module.Flat A C] [Module.Finite B C] [Module.Flat B C]
    (p : Ideal A) [p.IsPrime]
    [Fintype (p.primesOver B)] [Fintype (p.primesOver C)]
    [∀ q : p.primesOver B, Fintype (q.val.primesOver C)]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G C] [IsGaloisGroup G A C]
    {X : Type} [Fintype X] [MulAction G X] [MulAction.IsPretransitive G X]

theorem geometric_count (x₀ : X) (P₀ : p.primesOver C)
    (card : Fintype.card X = Module.finrank A B)
    (w : p.primesOver B → ℕ) (v : X → p.primesOver C → ℕ)
    (start : ∀ P, v x₀ P = w (contract p B P))
    (eqv : ∀ g : G, ∀ x P, v (g • x) (g • P) = v x P) :
    (∑ x, v x P₀) =
       ∑ q : p.primesOver B, w q * (q.val.ramificationIdx A * q.val.inertiaDeg A) := by
  let μ := fun P : p.primesOver C => P.val.ramificationIdx A * P.val.inertiaDeg A
  have fixed (g : G) (P : p.primesOver C) : μ (g • P) = μ P :=
    congrArg₂ (· * ·) (ramificationIdx_eq_of_isGaloisGroup p (g • P).val P.val G)
      (inertiaDeg_eq_of_isGaloisGroup p (g • P).val P.val G)
  have total : (∑ P, μ P) = Module.finrank A C := sum_ramification_inertia_eq_finrank p C
  have nonzero : 0 < Module.finrank A C := by
    rw [← total,show (∑ P, μ P) = Nat.card G from
      sum_ramification_inertia_eq_card (G:=G) p C]
    exact Nat.card_pos
  have cross := count_both G μ v fixed eqv x₀ P₀
  rw [total,card] at cross
  simp only [start,μ] at cross
  rw [weighted_tower (C:=C) p w, ← mul_assoc, mul_right_comm,
    Algebra.IsAlgebraic.finrank_mul_finrank] at cross
  exact Nat.eq_of_mul_eq_mul_left nonzero cross

#print axioms count_both
#print axioms geometric_count
end
end MultiplicationBudget.BReflection.GeometricMass
