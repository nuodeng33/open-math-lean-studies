module

public import LogRank.SymbolCost

/-! Nonexistence of a polylogarithmic certificate theorem using
even arbitrarily many near-affine auxiliary tests on one side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}
variable {u : X → Bool} {c : Bool}

theorem scale (t : ℕ) [NeZero t] :
    ∃ f : LocalInput t → Word t → Bool, Rigid f ∧ Full f t ∧
    (bitMatrix f).rank ≤ 16*t^5 ∧ Computes f (bitLength t) ∧
    (∀ b, SmallFit f b (bitLength t+1)) ∧
    ∀ b k, AffineRestricted f b k → t ≤ 2*(k+2)^3+2 := by
  obtain ⟨f,hr,hf,hm,hp⟩ := rigid_full t
  have ht : 1 ≤ t := NeZero.pos t
  have ht' := Nat.mul_le_mul ht ht
  have hu : rowLength t * symbolLength t ≤ 16*t^5 := by
    unfold rowLength symbolLength count rangeSize
    apply le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (show t*t+1 ≤ 2*(t*t) by omega) (show t+1 ≤ 2*t by omega)))
    apply le_of_eq
    ring
  refine ⟨f,hr,hf,hm.trans hu,hp,of_protocol hp,fun b k hk => ?_⟩
  obtain ⟨m,hm,U,V,hg,hl,hd⟩ := hr.restrict hk
  exact obstruction (by simp [Word]) hf hm hg hl hd

def AffineTest (b : Bool) : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    AffineRestricted f b (A*height (bitMatrix f).rank^p)

theorem scale_height (hn : 1 ≤ n) (hr : r ≤ 16*(2^n)^5) : height r ≤ 2*(7*n) := by
  have hu : r ≤ 2^(4+n*5) := by rw [pow_add,pow_mul]; exact hr
  have hv := height_mono hu
  rw [show height (2^(4+n*5)) = 4+n*5+1 by rw [height,Nat.log_pow (by decide)]] at hv
  omega

theorem not_affine (b : Bool) : ¬ AffineTest b := by
  rintro ⟨A,p,h⟩
  obtain ⟨n,hn,he⟩ := cubic_small (A*2^p) p
  obtain ⟨f,_,_,hr,_,_,hu⟩ := scale (2^n)
  have hx := hu b _ (h _ _ f)
  have hv := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (scale_height hn hr) p)
  rw [mul_pow,← Nat.mul_assoc] at hv
  exact he.not_ge (hx.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 2) 3)) 2))

end LogRank.Literals
