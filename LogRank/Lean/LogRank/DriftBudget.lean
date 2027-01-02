module

public import LogRank.DriftSelect
public import LogRank.ReachCut

/-! Evaluate the width, precision and survival cost on the simultaneous power schedule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {q e g p K : ℕ}

def scale (q g : ℕ) := PrismSweep.scale q (FacetFlow.base g q)

def responseBound (K : ℕ) := 2/(K:ℝ)^1200 + ReachCut.loss K

def reserve (K : ℕ) := K^1604

theorem ready (h : ReachCut.Ready q e g K p) (hr : r ≤ K^p) :
    Ready r ((r+1)^2*K^16001) (reserve K)
      (scale q g) ((K:ℝ)^1000)⁻¹ (responseBound K) := by
  have hs : 4 ≤ (K:ℝ) := by exact_mod_cast (le_trans (by decide : 4 ≤ 16) h.large16)
  have hk : 1 ≤ (K:ℝ) := by linarith only [hs]
  have h₁ : 1 ≤ (K:ℝ)^210007 := one_le_pow₀ hk
  refine ⟨PrismSweep.scale_pos (h.room hr).scale.pos,
    K,e,ReachCut.capacity p,ReachCut.budgetRank r K,q,Pulse.index q e,
    FacetFlow.base g q,g,q,ReachCut.loss K,h.large,h.eighth,h.budget,h.room hr,
    h.loss_pos,h.initial r,ReachCut.accuracy r K,h.width r,?_,rfl,?_,rfl⟩
  · rw [reserve,Nat.cast_pow,← pow_mul]
    apply (add_le_add le_rfl (h.fee hr)).trans
    refine le_trans ?_ (pow_le_pow_right₀ hk (by decide : 210008 ≤ 1604*131))
    rw [show 210008 = 210007 + 1 by decide,pow_succ (K:ℝ) 210007]
    linarith only [h₁,mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (K:ℝ)^210007)]
  rw [h.power,Nat.cast_pow]

end LogRank.Drift
