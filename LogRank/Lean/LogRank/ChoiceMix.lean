module

public import LogRank.ChoiceMixBase
public import LogRank.JointSelectBasic

/-! Constant alphabet size suffices for strong mixing at the full
three-branch scale of the four-input tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset ParityGrid
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {n c q e b : ℕ}

theorem Rate.mixed [Nonempty X] [Nonempty Y] (h : Rate f e) (hb : 2*b < e) :
    JointSelect.Mixed f b := by
  obtain ⟨K,hK,hc⟩ := h
  intro U V hU hV t
  by_contra! he
  have hm : U.card * V.card ≤ K := by
    apply hK U V (!t)
    intro x hx y hy
    have hh := he x hx y hy
    cases t <;> cases hf : f x y <;> simp_all
  have hp : Fintype.card X * Fintype.card Y ≤ 2^(2*b) * K := by
    apply (Nat.mul_le_mul hU hV).trans
    rw [mul_mul_mul_comm,← pow_add,two_mul]
    exact Nat.mul_le_mul_left _ hm
  have hk := Nat.pos_of_mul_pos_left (Nat.mul_pos Fintype.card_pos Fintype.card_pos |>.trans_le hp)
  exact (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hb) hk).not_ge (hc.trans hp)

theorem rate (n : ℕ) (hq : 2^(2*c+3) ≤ q) :
    Rate (address n q) (2*c*3^n+3) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact base hq
  | succ n ih =>
    apply next ih
    rw [pow_succ,← Nat.mul_assoc]
    omega

theorem mixed (n : ℕ) (hq : 2^(2*c+3) ≤ q) :
    JointSelect.Mixed (address n q) (c*3^n) := by
  have h : 0 < q := (by positivity : 0 < 2^(2*c+3)).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,h⟩⟩
  apply (rate n hq).mixed
  rw [← Nat.mul_assoc]
  omega

theorem strong (h : ℕ) :
    JointSelect.Mixed (ParityGrid.address h (2^131)) (64*3^h) :=
  mixed h (by decide)

end LogRank.ChoiceTree
