module

public import LogRank.FillVotes

/-!
Any two prescribed diffuse laws have a balanced coupling on
this very table. The joint density estimate is relative to
their product, including components of zero marginal mass.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open Unified LogRank.Positive Finset
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    {p : X → ℝ} {q : Y → ℝ} {f : X → Y → Bool} {g : I → I → Bool}
    {w : X → Y → ℝ} {H B J : ℕ}

structure Law (f : X → Y → Bool) (H : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (C : ℕ) (w : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ w x y
  one : mass w = 1
  left : row w = p
  right : col w = q
  density : ∀ x y, w x y ≤ C*(p x*q y)
  balanced : Balanced f H w

theorem Supply.matching [Nonempty X] [Nonempty Y] (h : Supply f H B J)
    (hp : Prior p B) (hq : Prior q B) (hj : 0 < J) (hb : 2 ≤ B)
    (hl : 4*(2^H)*H ≤ B) :
    ∃ w, Law f H p q (J*B^2+B) w := by
  let m := B*J-2*J
  have hm : m+2*J = B*J := Nat.sub_add_cancel (Nat.mul_le_mul_right _ hb)
  obtain ⟨u,hu⟩ := supply_steps h hp hq hj hm.le
  obtain ⟨v,hv,ht,hr,hc,hd⟩ := fill hu hp hq hj hm
  have hpB : 0 < B := by omega
  have he : 0 < (B:ℝ)*J := by positivity
  obtain ⟨hn,hm',h₁,h₂,h₃⟩ := complete hu hp hq hj hm hv hr hc hd hpB
  refine ⟨_,hn,hm',h₁,h₂,?_,(quiet_iff_balanced hm').mp ?_⟩
  · push_cast
    exact h₃
  intro b S T
  rw [hm',reward_scale,mul_left_comm]
  apply (inv_mul_lt_iff₀ he).mpr
  rw [mul_one]
  exact finish_vote hu hj hm hl hv ht _ _ _

def factor (H : ℕ) := ceiling H * base H ^ 2 + base H

def Flexible (g : I → I → Bool) (H : ℕ) : Prop :=
  ∀ (p q : I → ℝ), Prior p (base H) → Prior q (base H) →
    ∃ w, Law g H p q (factor H) w

theorem sizes (hh : 0 < H) : 2 ≤ base H ∧ 4*2^H*H ≤ base H := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 4*H)
  refine ⟨he,?_⟩
  apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := H)).le).trans
  rw [show 4 = (2:ℕ)^2 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem all_priors [Nonempty I] (h : Guard g H) (hs : Function.swap g = g) :
    Flexible g H := by
  intro p q hp hq
  obtain ⟨hb,hl⟩ := sizes h.pos
  exact (supplies h hs).matching hp hq (Nat.two_pow_pos _) hb hl

end LogRank.Coupling
