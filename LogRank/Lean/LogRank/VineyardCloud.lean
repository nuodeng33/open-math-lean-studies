module

public import LogRank.VineyardAffine
public import LogRank.VineyardLocal

/-! One simultaneous selection before specifying any tests, directions, or side coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



def allowance (r θ : ℝ) (D : ℕ) : ℝ := θ^(4*D+4)/(64*r)

structure Cloud (z : X → I → ℝ) (D : ℕ) (r θ : ℝ) : Prop where
  pos : 0 < r
  theta : 0 < θ
  small : θ ≤ 1
  size : (Fintype.card I : ℝ)+1 ≤ r
  unit : ∀ x, en (z x) ≤ 1
  second : ∀ v, r * (∑ x, (z x ⬝ᵥ v)^2) ≤ (Fintype.card X:ℝ) * en v
  angle : ∀ v, en v ≤ 1 →
    ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ allowance r θ D * Fintype.card X

variable {S T : Finset X}

structure Prepared (z : X → I → ℝ) (D : ℕ) (r θ : ℝ) (S : Finset X)
    : Prop extends Cloud z D r θ where
  chosen : Best (augmented z) (envelope D θ z) r S

theorem Cloud.cov (h : Cloud z D r θ) (v : I → ℝ) (hv : en v ≤ 1) :
    r * ∑ x, (z x ⬝ᵥ v)^2 ≤ (Fintype.card X:ℝ) :=
  (h.second v).trans (mul_le_of_le_one_right (by positivity) hv)

theorem allow_le (hr : 0 < r) (ht : 0 < θ) (ho : θ ≤ 1) (he : n ≤ 4*D+4) :
    allowance r θ D ≤ θ^n/(64*r) :=
  div_le_div_of_nonneg_right (pow_le_pow_of_le_one ht.le ho he) (by positivity)

theorem Cloud.allows (h : Cloud z D r θ) : allowance r θ D ≤ θ^(4*D)/r :=
  (allow_le h.pos h.theta h.small (Nat.le_add_right _ _)).trans
    (div_le_div_of_nonneg_left (pow_nonneg h.theta.le _) h.pos (by linarith only [h.pos]))

theorem Cloud.choose (h : Cloud z D r θ) : ∃ S : Finset X, Prepared z D r θ S := by
  obtain ⟨S,hs⟩ := best (augmented z) (envelope D θ z) r
  exact ⟨S,h,hs⟩

theorem Prepared.half [Nonempty X] (h : Prepared z D r θ S) :
    (Fintype.card X:ℝ) ≤ 2 * S.card := by
  have hr : ((augmented z).rank : ℝ) ≤ r :=
    (Nat.cast_le.mpr (augmented_rank z)).trans (by simpa using h.size)
  exact h.chosen.half h.pos hr
    (envelope_mass h.pos h.theta h.small h.allows h.unit h.cov h.angle)

theorem Prepared.nonempty [Nonempty X] (h : Prepared z D r θ S) : S.Nonempty := by
  have hl := h.half
  have hp : 0 < (Fintype.card X:ℝ) := by positivity
  exact card_pos.mp (by exact_mod_cast (show 0 < (S.card:ℝ) by linarith))

end LogRank.Vineyard
