module

public import LogRank.VineyardLinear

/-! All erasures and side dictionaries are tested against the very same selected set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S T : Finset X} {H : Matrix X J ℝ}

def loss (z : X → I → ℝ) (S T : Finset X) : ℝ :=
  (scanRank (augmented z) S:ℝ) - scanRank (augmented z) (S \ T)

def rate (θ k : ℝ) := min (9/8 * θ^2) (√(32 / k))

theorem rate_nn (θ k : ℝ) : 0 ≤ rate θ k :=
  le_min (by positivity) (by positivity)

theorem Prepared.cut [Nonempty X] (h : Prepared z D r θ S)
    (ht : T ⊆ S) (hk : 0 < loss z S T) :
    (Fintype.card X:ℝ)*loss z S T ≤ 8*r*T.card ∧
    cost (envelope D θ z) T ≤ min (2*θ^4) (32 / loss z S T) * (T.card:ℝ)^2 := by
  have hd : scanRank (augmented z) (S \ T) < scanRank (augmented z) S :=
    Nat.cast_lt.mp (sub_pos.mp hk)
  obtain ⟨hc,hg⟩ := h.chosen.loss h.pos ht hd
  have h1 : 1 ≤ loss z S T := by
    rw [loss,le_sub_iff_add_le,add_comm]
    exact_mod_cast hd
  have hb := (le_mul_of_one_le_right (Nat.cast_nonneg _)
    h1).trans hc
  refine ⟨hc,?_⟩
  rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
  refine le_min (local_envelope T hb h.pos h.theta h.small le_rfl h.unit h.angle) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  exact hg

theorem Prepared.response [Nonempty X] (h : Prepared z D r θ S) (ht : T ⊆ S)
    (he : Exposes (augmented z) S T)
    (hh : ∀ x y, |(H*Hᵀ) x y| ≤ envelope D θ z x y) (u : J → ℝ) :
    ∑ x ∈ T, ((H *ᵥ u) x)^2 ≤ rate θ (loss z S T) * T.card * en u := by
  have hk : 0 < loss z S T := sub_pos.mpr (Nat.cast_lt.mpr he.decrease)
  have hS := (h.chosen.support h.pos ht he).1
  have hl := (h.cut ht hk).2
  rw [rate,min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (en_nn _)]
  apply le_min
  · exact local_response_mean T u hh (by positivity) (fun y _ =>
      local_mean_column T hS h.pos h.theta h.small
        (allow_le h.pos h.theta h.small (by omega)) h.unit h.angle y)
  · apply local_response T u hh (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    exact hl.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

end LogRank.Vineyard
