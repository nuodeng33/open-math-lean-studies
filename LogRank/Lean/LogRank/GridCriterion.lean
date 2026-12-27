module

public import LogRank.GridMenus

/-! A test at a single finite size for each rank cap.
The size is shared by every table below that cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

def AtSize (R n : ℕ) : Prop :=
  ∀ g : Fin (2^n) → Fin (2^n) → Bool, (bitMatrix g).rank ≤ R →
    HasSquare g (side (2*R) n)

def Test : Prop :=
  ∃ A t : ℕ, ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ n ≤ A*height R^t ∧ AtSize R n

omit [Nonempty X] [Nonempty Y] in
theorem AtSize.protocol (h : AtSize R n) (hn : 0 < n) (hf : (bitMatrix f).rank ≤ R) :
    Computes f (bits R n) := by
  have ht : Ramsey f R n := fun l r => h _ ((rank_pullInputs f l r).trans hf)
  exact ht.protocol hn hf

theorem menu_size (A t R : ℕ) :
    2*(A*height R^t+height R+6) ≤ 2*(A+7)*height R^(t+1) := by
  have hh := height_pos R
  have h₁ : height R^t ≤ height R^(t+1) := Nat.pow_le_pow_right hh (by omega)
  have h₂ : height R ≤ height R^(t+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hh (show 1 ≤ t+1 by omega)
  rw [Nat.mul_assoc 2 (A+7),Nat.add_mul (A:ℕ) 7]
  exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left A h₁; omega)

theorem menus_test (h : PolyMenus) : Test := by
  obtain ⟨A,t,h⟩ := h
  let D (R : ℕ) := A*height R^t
  refine ⟨2*(A+7),t+1,fun R => ⟨2*(D R+height R+6),by omega,menu_size A t R,?_⟩⟩
  intro g hg
  have hx : (bitMatrix g).rank ≤ R := hg
  have he : A*height (bitMatrix g).rank^t ≤ D R :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hx) _)
  exact (ramsey_of_menus (fun b => h _ _ g b) (length_price (R := R)
    (m := D R+height R+6) (by omega))) id id

theorem cost_bound {A t : ℕ} (h : n ≤ A*height R^t) :
    bits R n ≤ 64*(A+1)*height R^(t+2) := by
  let u := height R
  have hp : 1 ≤ u := height_pos _
  have hh : 1 ≤ u^t := one_le_pow₀ hp
  have he := Nat.mul_le_mul (show 2+u ≤ 3*u by omega) (Nat.mul_le_mul_left 16 h)
  change (2+u)*(16*n) ≤ 3*u*(16*(A*u^t)) at he
  change u*((2+u)*(16*n)+4+u)+4 ≤ 64*(A+1)*u^(t+2)
  rw [pow_add]
  nlinarith only [Nat.mul_le_mul_left u he,Nat.mul_le_mul_left (u^2) hh,
    Nat.zero_le (A*u^t*u^2),show u ≤ u^2 by nlinarith,hp]

theorem Test.claim (h : Test) : Claim := by
  obtain ⟨A,t,h⟩ := h
  refine claim_iff_polyCost.mpr ⟨64*(A+1),t+2,fun _ _ _ _ f => ?_⟩
  obtain ⟨n,hn,hd,he⟩ := h (bitMatrix f).rank
  exact (he.protocol hn le_rfl).weaken (cost_bound hd)

theorem claim_iff_test : Claim ↔ Test :=
  ⟨fun h => menus_test (claim_iff_menus.mp h),Test.claim⟩

end LogRank.Grid
