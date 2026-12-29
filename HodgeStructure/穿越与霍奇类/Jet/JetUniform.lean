import JetOrbit
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace JetChoices

open Matrix Finset Polynomial

variable {ι K σ : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem common {σ : Type} [Fintype σ] (N : ℕ) (good : σ → ℤ → Prop)
    (h : ∀ s, ∃ F : Finset ℤ, F.card ≤ N ∧ ∀ k, k ∉ F → good s k) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (Fintype.card σ : ℤ)*N ∧ ∀ s, good s k := by
  classical
  choose F a b using h
  let H := univ.biUnion F
  have hh : H.card ≤ Fintype.card σ * N := by
    have h1 : ∑ s, (F s).card ≤ ∑ _s : σ, N := sum_le_sum fun i _ => a i
    exact card_biUnion_le.trans (h1.trans (by simp))
  let Q := (Fintype.card σ : ℤ)*N
  have hq : (Icc 0 Q).card > H.card := by
    rw [Int.card_Icc]
    unfold Q
    have hn : (H.card : ℤ) ≤ (Fintype.card σ : ℤ)*N := by exact_mod_cast hh
    omega
  obtain ⟨k, hk,hf⟩ := exists_mem_notMem_of_card_lt_card hq
  obtain ⟨x,y⟩ := mem_Icc.mp hk
  exact ⟨k,x,y,fun s => b s k (fun ht => hf (mem_biUnion.mpr ⟨s,mem_univ _,ht⟩))⟩

variable {G : σ → Type} [∀ s, TopologicalSpace (G s)] [Fintype σ]

theorem oneTime (D : ∀ s, Data ι K (G s)) (p : σ → ℤ[X]) (h : ∀ s, Counts (D s) (p s))
    (hp : ∀ s k, 0 ≤ (p s).eval k) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (Fintype.card σ : ℤ)*(↑(2*Fintype.card ι : ℕ)) ∧
      ∀ s, Pass (D s) k :=
  common _ (fun s k => Pass (D s) k) (fun s => misses (D s) (p s) (h s) (hp s))

theorem fullOnce {G : (Fin 21 → Bool) → Type}
    [∀ s, TopologicalSpace (G s)]
    (D : ∀ s, Data (Fin 21) K (G s)) (p : (Fin 21 → Bool) → ℤ[X])
    (h : ∀ s, Counts (D s) (p s)) (hp : ∀ s k, 0 ≤ (p s).eval k) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 88080384 ∧ ∀ s, Pass (D s) k := by
  simpa using oneTime D p h hp

end JetChoices
