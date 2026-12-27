module

public import LogRank.GridProtocol
public import LogRank.Menu

/-! In the opposite direction a fixed menu for each color
guarantees a square in every sufficiently long pair of lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {d : ℕ}

omit [Nonempty X] [Nonempty Y] in
theorem square_from_covers (h₀ : Covers f false (2^d)) (h₁ : Covers f true (2^d))
    (hx : 2^(d+1)*m ≤ Fintype.card X) (hy : 2^(d+1)*m ≤ Fintype.card Y) :
    HasSquare f m := by
  have eh : 0 < 2^d + 2^d := by positivity
  obtain ⟨U,_,V,_,hu,hv,_,b,hb⟩ :=
    large_block_of_two_covers eh h₀ h₁ univ univ
  rw [pow_succ,Nat.mul_two,← card_univ] at hx hy
  have he₁ : Fintype.card (Fin m) ≤ Fintype.card ↥U := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact Nat.le_of_mul_le_mul_left (hx.trans hu) eh
  have he₂ : Fintype.card (Fin m) ≤ Fintype.card ↥V := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact Nat.le_of_mul_le_mul_left (hy.trans hv) eh
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le he₁
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le he₂
  exact ⟨b,l.trans ⟨Subtype.val,Subtype.val_injective⟩,r.trans ⟨Subtype.val,Subtype.val_injective⟩,
    fun i j => hb _ (l i).property _ (r j).property⟩

omit [Nonempty X] [Nonempty Y] in
theorem ramsey_of_menus (h : ∀ b, MenuBound f b (2^d))
    (he : 2^(d+1)*side (2*R) n ≤ 2^n) : Ramsey f R n := by
  intro l r
  have hc b := ((covers_iff_menu f b (Nat.two_pow_pos _)).mpr (h b)).pullInputs l r
  exact square_from_covers (hc false) (hc true) (by simpa using he) (by simpa using he)

theorem twice_le_pow (t : ℕ) : 2*t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    by_cases ha : t=0
    · subst t; decide
    omega

theorem length_price (hd : d+height R+6 ≤ m) :
    2^(d+1)*side (2*R) (2*m) ≤ 2^(2*m) := by
  rw [show 2*m = m+m from Nat.two_mul m]
  rw [pow_add _ m m]
  have ht : 2^(d+1) * (16*(2*R)) ≤ 2^m := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16
      (Nat.mul_le_mul_left 2 (lt_two_height R).le)))
    rw [pow_add _ (d+height R),pow_add,pow_succ]
    ring_nf
    exact le_rfl
  unfold side
  rw [← Nat.mul_assoc,← Nat.two_mul]
  exact Nat.mul_le_mul ht (twice_le_pow _)

end LogRank.Grid
