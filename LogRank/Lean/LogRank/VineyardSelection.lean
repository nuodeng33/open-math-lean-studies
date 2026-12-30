module

public import LogRank.VineyardCloud
public import LogRank.VineyardCap
public import LogRank.VineyardWhiten
public import LogRank.RankDesignChart

/-! Reduction from the ordinary real rank of the zero-one matrix. No promise on the orientation of the target table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



structure Scale (r θ : ℝ) (n : ℕ) : Prop where
  theta : 0 < θ
  small : θ ≤ 1
  room : 36 ≤ r*θ^4
  stages : 9 ≤ (n:ℝ)*θ^4

theorem Scale.one (h : Scale r θ n) : 1 ≤ r := by
  have hp := h.theta
  have hq := pow_le_one₀ hp.le h.small (n := 4)
  by_contra! hh
  linarith only [h.room,hq,mul_lt_mul_of_pos_right hh (pow_pos hp 4)]

theorem Scale.positive (h : Scale r θ n) : 0 < r := zero_lt_one.trans_le h.one

theorem Scale.limit (h : Scale r θ n) (D : ℕ) :
    0 < allowance r θ D ∧ allowance r θ D ≤ 1/2 := by
  have hp := h.theta
  have hr := h.positive
  refine ⟨by unfold allowance; positivity,?_⟩
  apply (allow_le hr hp h.small (Nat.zero_le _)).trans
  rw [pow_zero,div_le_iff₀ (by positivity)]
  linarith only [h.one]

omit [Fintype Y] in
theorem Scale.compress (h : Scale r θ n) (D : ℕ)
    [Nonempty X] (u : X → I → ℝ) (b : Y → I → ℝ)
    (hi : (Fintype.card I:ℝ)+1 ≤ r) (hu : ∀ x, en (u x) ≤ 1)
    (hb : ∀ y, en (b y) ≤ r) (ht : ∀ x y, |u x ⬝ᵥ b y| ≤ 1) :
    ∃ (U : Finset X) (z : ↥U → I → ℝ) (c : Y → I → ℝ),
      U.Nonempty ∧ (Fintype.card X:ℝ) ≤ (2/allowance r θ D)^n * U.card ∧
      Cloud z D r θ ∧ (∀ y, en (c y) ≤ 2*r) ∧ ∀ (x : ↥U) y, z x ⬝ᵥ c y = u x ⬝ᵥ b y := by
  have hp := h.theta
  obtain ⟨hd,hs⟩ := h.limit D
  have hρ : 0 < θ^2/3 := by positivity
  obtain ⟨U,v,hn,hc,ha⟩ := cap u hu hρ hd hs
    (show 1 ≤ (n:ℝ)*(θ^2/3)^2 by linarith only [h.stages])
  let u' : ↥U → I → ℝ := fun i => u i
  obtain ⟨P,c,hP,hq,hw,he,hcov⟩ := whiten u' b h.positive hb (fun i => ht i)
  refine ⟨U,fun i => P *ᵥ u' i,c,hn,hc,⟨h.positive,h.theta,h.small,hi,?_,hcov,?_⟩,hw,he⟩
  · exact fun i => (hq _).trans (hu i)
  rw [← Fintype.card_coe] at ha
  have hl := cap_after u' v P hP hq hρ hs
    (show 4 ≤ r*(θ^2/3)^2 by linarith only [h.room]) hcov ha
  rwa [show 3*(θ^2/3) = θ^2 by ring] at hl

end LogRank.Vineyard
