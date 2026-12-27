module

public import LogRank.SharedProtocol

/-! The converse uses the finite-cover theorem for each layer, then
fixes the entire tuple of diagonal menu indices at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

variable {d : ℕ}

theorem clique_from_menus (g : Fin t → Layer N) (hd : ∀ i j, g i j j = true)
    (h : ∀ i, MenuBound (g i) true (2^d)) (hs : 2^(t*d)*s ≤ N) : Common g s := by
  classical
  have hm (i : Fin t) := (covers_iff_menu (g i) true (Nat.two_pow_pos _)).mpr (h i)
  unfold Covers at hm
  choose A B ha using hm
  have hp (j : Fin N) (i : Fin t) := (ha i j j).mp (hd i j)
  choose p h₁ h₂ using hp
  obtain ⟨v,l,hl⟩ := same_class (s := s) p (by
    rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,Nat.mul_comm d])
  refine ⟨l,fun i j k => (ha _ _ _).mpr ⟨v i,?_,?_⟩⟩
  · rw [← congrFun (hl j) i]
    exact h₁ _ _
  rw [← congrFun (hl k) i]
  exact h₂ _ _

theorem many_menu_price (d t : ℕ) : 2^(t*d)*(t*(2*(d+1))) ≤ 2^(t*(2*(d+1))) := by
  let z := t*(d+1)
  have hz := twice_le_pow z
  rw [show t*(2*(d+1)) = 2*z by unfold z; ring]
  apply (Nat.mul_le_mul_left _ hz).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold z; rw [Nat.mul_add]; omega)

def EveryLayer : Prop :=
  ∃ A p : ℕ, ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ n ≤ A*height R^p ∧
    ∀ t : ℕ, Shared R t n (t*n)

theorem all_layers (e : PolyMenus) : EveryLayer := by
  obtain ⟨A,p,h⟩ := e
  let C := A*4^p
  refine ⟨2*(C+1),p,fun R => ?_⟩
  let d := C*height R^p
  refine ⟨2*(d+1),by omega,?_,fun t g _ hd hr => ?_⟩
  · rw [Nat.mul_assoc 2 (C+1),Nat.add_mul,Nat.one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (one_le_pow₀ (height_pos R)) _)
  apply clique_from_menus g hd _ (many_menu_price d t)
  intro i
  have hs : height (bitMatrix (g i)).rank ≤ 4*height R := by
    have hu := (height_mono (hr i)).trans
      (Dilute.height_power (Nat.succ_pos R) (by decide : 0 < 2))
    have := height_succ R
    have := height_pos R
    omega
  have ht : A*height (bitMatrix (g i)).rank^p ≤ d := by
    have hh := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hs p)
    rw [mul_pow,← Nat.mul_assoc A (4^p)] at hh
    exact hh
  apply (covers_iff_menu _ _ (Nat.two_pow_pos _)).mp
  exact ((covers_iff_menu _ _ (Nat.two_pow_pos _)).mpr (h _ _ (g i) true)).mono
    (Nat.pow_le_pow_right (by decide) ht)

end LogRank.Grid
