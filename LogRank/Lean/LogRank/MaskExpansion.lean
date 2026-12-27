module

public import LogRank.LargeThick

/-! On a set missing at most a prescribed fraction of the inputs,
every common-parameter subspace of the ambient space expands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Relations Unified Exceptional Matrix Finset
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {f : X → Y → Bool} {H : ℕ}

def toll (H : ℕ) := 2048*H^3
def capacity (H : ℕ) := (budget H+1)*budget H

def Expands (M : Matrix X Y ℝ) (l : I → X) (K : ℕ) (P : Space I) : Prop :=
  K*M.rank*dim P < K*dim (pull l (space M) * P) + 2*M.rank*dim P

def Ready (M : Matrix X Y ℝ) (E : Space X) (A : Finset X) (K : ℕ) : Prop :=
  ∀ P ≤ pull (Subtype.val : ↥A → X) E, 0 < dim P → Encoded P K →
    Expands M (Subtype.val : ↥A → X) K P

theorem toll_bound (hh : 0 < H) : 64*budget H^3+(toll H+capacity H) ≤ price H := by
  have h₁ := Nat.pow_le_pow_right hh (by decide : 2 ≤ 6)
  have h₂ := Nat.pow_le_pow_right hh (by decide : 3 ≤ 6)
  have h₃ := Nat.pow_le_pow_right hh (by decide : 4 ≤ 6)
  unfold toll capacity budget price
  rw [show 64*(64*H^2)^3=2^24*H^6 by ring,
    show (64*H^2+1)*(64*H^2)=4096*H^4+64*H^2 by ring]
  omega

theorem reserve [Nonempty X] (h : Guard f H) (E : Space X) (he : dim E ≤ 2^capacity H) :
    ∃ A : Finset X, A.Nonempty ∧ Almost A (2^toll H) ∧ Ready (bitMatrix f) E A (budget H) := by
  have hp := h.pos
  have ht : 2 ≤ 2^toll H := by
    have : 0 < toll H := by unfold toll; positivity
    exact Nat.pow_le_pow_right (by decide : 0 < 2) this
  obtain ⟨A,ha,hu,hw⟩ := large_thick (D := 2^(toll H+capacity H)) E ht
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ he) (Nat.two_pow_pos _)
  refine ⟨A,ha,hu,fun S hS hs he => ?_⟩
  have hl := h.keep.lock ((by decide : 0 < 64).trans_le h.large) (hp.trans_le h.limit)
    le_rfl (toll_bound hp)
  exact hl.expands (h.height.trans h.limit) hw le_rfl hs hS he

end LogRank.Masking
