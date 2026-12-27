module

public import LogRank.DiagonalClique

/-! One graph order for each rank cap suffices. The tested clique
size is only linear in the square root of that cap and the logarithm
of the graph order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

theorem menus_graph (h : PolyMenus) : GraphTest := by
  obtain ⟨A,t,h⟩ := h
  let C := A*4^t
  refine ⟨2*(C+7),t+1,fun R => ?_⟩
  let d := C*height R^t
  let m := d+height R+6
  let n := 2*m-1
  have hn : n+1 = 2*m := by unfold n m; omega
  refine ⟨n,by unfold n m; omega,(show n ≤ 2*m by unfold n; omega).trans
    (menu_size C t R),?_⟩
  intro g _ hg hr
  have hs : height (bitMatrix g).rank ≤ 4*height R := by
    have he := (height_mono hr).trans
      (Dilute.height_power (Nat.succ_pos R) (by decide : 0 < 2))
    have ht := height_succ R
    have hp := height_pos R
    omega
  have hd : A*height (bitMatrix g).rank^t ≤ d := by
    have he := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hs t)
    rw [mul_pow,← Nat.mul_assoc] at he
    exact he
  have hc : Covers g true (2^d) :=
    ((covers_iff_menu g true (Nat.two_pow_pos _)).mpr (h _ _ g true)).mono
      (Nat.pow_le_pow_right (by decide) hd)
  apply diagonal_clique hc hg
  rw [Fintype.card_fin]
  have ht := length_price (R := R) (m := m) (d := d) le_rfl
  rw [← hn,pow_succ 2 n,pow_succ 2 d,Nat.mul_right_comm] at ht
  omega

theorem claim_iff_graph : Claim ↔ GraphTest :=
  ⟨fun h => menus_graph (claim_iff_menus.mp h),fun h => h.to_test.claim⟩

end LogRank.Grid
