module

public import LogRank.EchoPrice

/-! One core independent of the real-valued observations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y]

/-- Both assertions hold on the same table with the same exponent.
Each choice of W or u is followed by its own exceptional set. -/
structure Geometry (f : X → Y → Bool) (k : ℕ) : Prop where
  rank : 2 ≤ (bitMatrix f).rank
  gaps : ∀ v : Y → ℝ, v ≠ 0 →
    (starts f v).card * (bitMatrix f).rank^(3+8*k) ≤ Fintype.card X
  fiber : ∀ W : Submodule ℝ (Y → ℝ), finrank ℝ W ≤ k →
    (univ.filter fun x => ¬rigid f W x).card * (bitMatrix f).rank^k ≤ Fintype.card X
  overlap : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E], finrank ℝ E < k →
    ∀ u : Y → E, (deep u k).Nonempty ∧ ∃ A : Finset X,
      A.card * (bitMatrix f).rank^k ≤ Fintype.card X ∧
      ∀ x ∉ A, ∀ w : Bool, ∀ D : Finset Y, budget (bitMatrix f).rank k * D.card ≤
        Fintype.card Y → deep u k ⊆ hull u (side (f x) w D)

theorem geometry (hc : Stable f d (4+8*k)) (hr : 2 ≤ (bitMatrix f).rank) : Geometry f k := by
  refine ⟨hr,?_,?_,?_⟩
  · intro v hv
    exact shift (a:=3+8*k) (by rw [show 3+8*k+1=4+8*k by omega]; exact hc) hr hv
  · intro W hw
    exact strip_rate hr ((projection hc (by omega) hr W hw).trans
      (Nat.mul_le_mul_right _ (fee_bound hr)))
  intro E _ _ _ _ _ _ _ _ hh u
  obtain ⟨h,A,ha,he⟩ := both hc le_rfl u hh
  have hk : k ≤ (bitMatrix f).rank := by have := stable_size hc hr; omega
  exact ⟨h,A,strip_rate hr (ha.trans (Nat.mul_le_mul_right _ (allowance hr hk))),he⟩

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (k : ℕ) :
    detCommComplexity f ≤ cutoff r (4+8*k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      Fintype.card I ≤ 2^r ∧ Fintype.card J ≤ 2^r ∧ (commMatrix g).rank ≤ r ∧
        Geometry g k ∧ Geometry (Function.swap g) k := by
  by_cases hd : detCommComplexity f ≤ cutoff r (4+8*k)
  · exact .inl hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀,h₁,h₂,h₃⟩ := small hr (lt_of_not_ge hd)
  exact .inr ⟨I,J,iI,iJ,l,e,h₂,h₃,h₁,geometry h h₀,geometry h.swap (by rwa [swap_rank])⟩

end LogRank.Echo
