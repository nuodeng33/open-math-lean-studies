module

public import LogRank.FactorMenus

/-! Apply the factor bound to protocols of arbitrary depths on
the component functions, including layers of unequal ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

open StructureCompetition LogRankConjecture
variable {g : Layer N}

variable {I : Type} [Fintype I] {F : I → Layer N}

theorem Combines.messages (e : Combines g F) (hd : ∀ i, g i i = true)
    (hm : ¬ mono g m) :
    N < 2^(∑ i, (detCommComplexity (F i)+1))*m := by
  classical
  have h := e.count hd hm (fun i _ => 2^detCommComplexity (F i))
    (fun _ => Nat.two_pow_pos _) (fun i b => (computes_min _).covers b)
  have he (i : I) : 2^detCommComplexity (F i)+2^detCommComplexity (F i) =
      2^(detCommComplexity (F i)+1) := by rw [pow_succ,mul_two]
  simp only [he,prod_pow_eq_pow_sum] at h
  exact h

theorem Combines.ranks (e : Combines g F) (hd : ∀ i, g i i = true)
    (hm : ¬ mono g m) :
    N < 2^(∑ i, (400064*(Nat.sqrt (bitMatrix (F i)).rank+1)+1))*m := by
  apply (e.messages hd hm).trans_le
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  exact sum_le_sum fun i _ => Nat.add_le_add_right (SparsePhase.root (F i)) 1

def PriceGap (g : Layer N) (m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : I → Layer N), Combines g F →
    ∀ K : I → Bool → ℕ, (∀ i b, 0 < K i b) → (∏ i, (K i false+K i true))*m ≤ N →
      ∃ i b, 1 ≤ menuError (F i) b (K i b) ∧
        ∀ (J : Type) [Finite J] [Nonempty J] (S : J → Set ℝ) (T : Set ℝ) (δ : ℝ),
          MenuObservation (F i) b S T δ → 1-4*δ ≤ W S T (K i b) - W_inf S T

theorem competition {v : ℕ} (hv : 0 < v) (h : 2^v*3^u < 3^v) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ p : ℕ, height N^u ≤ p^v ∧
      ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
      (bitMatrix g).rank^p ≤ N ∧ ¬ mono g (homogeneousSize N) ∧
      (height N ≤ detCommComplexity g + height (height N)+4 ∧
        detCommComplexity g ≤ height N + 1) ∧
      MenuSeparation g (homogeneousSize N) ∧ PriceGap g (homogeneousSize N) := by
  obtain ⟨N₀,he⟩ := ramsey_power hv h
  refine ⟨N₀,fun N hn => ?_⟩
  obtain ⟨p,hp,g,hs,hd,hr,hm⟩ := he N hn
  exact ⟨p,hp,g,hs,hd,hr,hm,near_index hd hm,stable_menus hd hm,
    fun _ _ _ _ e => e.defect hd hm⟩

end LogRank.FourTree
