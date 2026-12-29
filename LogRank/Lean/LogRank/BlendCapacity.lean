module

public import LogRank.BlendIteration

/-! Pay separately for the initial rank and the growth of the active alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


def threshold (k : ℕ) := (2*k+2)^65536

structure Room (p k v b : ℕ) : Prop where
  pos : 1 ≤ k
  scale : threshold k ≤ v
  power : b = v^k
  both : 2^(64*(2*p+4))*threshold k^k ≤ b

theorem Room.support (h : Room p k v b) : Support b p := by
  refine ⟨budget_base h.pos h.scale h.power,?_⟩
  exact (Nat.le_mul_of_pos_right _ (by unfold threshold;positivity)).trans h.both

theorem Room.enough (h : Room p k v b) :
    (p+1+stepCost p*(2*k*k))*((8*k)^k*k) ≤ b := by
  have hp : p+1 ≤ 2^p := Nat.lt_two_pow_self
  have hs : stepCost p ≤ 2^p * stepCost k := calc
    _ ≤ (p+1)*stepCost k := by unfold stepCost;nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ hp
  have ht : p+1 ≤ 2^p*(k+1) := hp.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hh : p+1+stepCost p*(2*k*k) ≤ 2^p*(k+1+stepCost k*(2*k*k)) := by
    rw [mul_add,← mul_assoc (2^p)]
    exact Nat.add_le_add ht (Nat.mul_le_mul_right _ hs)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega : p≤64*(2*p+4)))
    (budget_grade (v := threshold k) h.pos le_rfl rfl)).trans h.both

end LogRank.Blend
