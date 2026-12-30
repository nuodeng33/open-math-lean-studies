module

public import LogRank.AsymBits
public import LogRank.AsymSquare

/-! One actual protocol pays both directional costs at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

theorem pay (hn : 1 ≤ n) (hr : height r ≤ n*n) (ha : 2*n ≤ a) :
    height r*(2^a+height r)+2 ≤ 2^(a+2*n+2) := by
  have hh : height r ≤ 2^(2*n) := by
    rw [Nat.mul_comm 2 n,pow_mul,sq]
    exact hr.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  have hx := hh.trans (Nat.pow_le_pow_right (by decide) ha)
  have h₀ : 2^a+height r ≤ 2^(a+1) := by rw [pow_succ'];omega
  have hb := Nat.mul_le_mul hh h₀
  rw [← pow_add] at hb
  have he : 2 ≤ 2^(2*n+(a+1)) := (by decide : 2 ≤ 2^1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show a+2*n+2 = 2*n+(a+1)+1 by omega,pow_succ']
  omega

variable [Fintype X] [Fintype Y]

theorem fast_left (hn : 1 ≤ n) (hr : height r ≤ n*n) (hf : (commMatrix f).rank ≤ r) :
    Within f (2^(1600010*n)) (2^(1140010*((height n+1)*n))) := by
  obtain ⟨P,he,h₁,h₂,_⟩ := Blocks.protocol (root_sizes hn hr) hf
  have hm : n ≤ (height n+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨P,he,h₁.trans ((pay hn hr (by omega)).trans ?_),?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  apply h₂.trans
  apply (Nat.add_le_add_left (by decide : 1 ≤ 2) _).trans
  exact (pay hn hr (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))

end LogRank.Asym
