module

public import LogRank.BandsSelected

/-! Simultaneous lower estimate on one common degree-three Boolean instance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


theorem cubic_lower (B : Type) [Fintype B] [DecidableEq B] [DecidableEq A] (i : ℕ)
    (l : A → ℕ) :
    ((Fintype.card B:ℝ) + 1) * weight l / 576 ≤
      energy (fun a => Exchange.pair (witness i l) i (l a))
        (selected B (single none) major) := by
  rw [energy,le_div_iff₀ (by positivity),weight,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  let C (u : A) := Exchange.pair (witness i l) i (l u)
  refine le_trans ?_ (emit_sq (B := B) a (minKey a) (single none) major C)
  change _ ≤ (((Fintype.card B:ℝ)+1) * entry i l a)^2
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (entry_sq i l a)
    (sq_nonneg ((Fintype.card B:ℝ)+1)))

/-- This test uses only degree three, Boolean points, starting stage m,
and a single basis input that works for every schedule. -/
def CubePrice (g : Schedule) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ,
    energy (fun a => Exchange.pair (witness m (g m n)) m (g m n a))
      (selected (Fin n) (single none) major) ≤ K * (m+n:ℝ)

theorem cube_price {g : Schedule} (h : OnMoments g) : CubePrice g := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,?_⟩
  intro m n
  have hu : en (witness m (g m n)) ≤ 1 := by
    simpa only [Fintype.card_fin] using witness_small (g m n)
  have hv := h m n m 3 cube ∅ _ hu (witness_mem m (g m n)) _
    (selected_sym (single none) major)
  rwa [selected_norm,mul_one] at hv

theorem admissible {g : Schedule} (h : CubePrice g) : Admissible g := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨576*K,by positivity,?_⟩
  intro m n
  have hv := (cubic_lower (Fin n) m (g m n)).trans (h m n)
  rw [Fintype.card_fin] at hv
  linarith only [hv]

end LogRank.Bands
