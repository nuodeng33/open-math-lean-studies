module

public import LogRank.AddressModels

/-! The missing step is a rank comparison. Allow an arbitrary
finite description for each input graph. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Address

open Finset Orbit
variable {X I Q : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {f : Finset I → Bool} {g : X → X → Bool}
    {m n d r t : ℕ}

open Profile
variable [Fintype X] [Fintype Q] {R k : ℕ}

def ModelTest : Prop :=
  ∃ A k : ℕ, ∀ R : ℕ, ∀ (X : Type) [Fintype X] (g : X → X → Bool),
    Function.swap g = g → (∀ i, g i i = true) → (bitMatrix g).rank ≤ (R+1)^2 →
      Realizes g (2^(A*height R^k))

theorem of_menus (h : PolyMenus) : ModelTest := by
  obtain ⟨A,k,h⟩ := h
  refine ⟨A*4^k,k,fun R X _ g _ hd hr => ?_⟩
  have hs : height (bitMatrix g).rank ≤ 4*height R := by
    have hu := (height_mono hr).trans
      (Dilute.height_power (Nat.succ_pos R) (by decide : 0 < 2))
    have := height_succ R
    have := height_pos R
    omega
  have ht := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hs k)
  rw [mul_pow,← Nat.mul_assoc] at ht
  have hc := (covers_iff_menu g true (Nat.two_pow_pos _)).mpr (h _ _ g true)
  exact ((of_cover hc hd).mono (Nat.pow_le_pow_right (by decide) ht)).realizes

theorem measure {A : ℕ} (k R : ℕ) :
    2*(30*height (2^(A*height R^k))^4+1) ≤ (60*(A+1)^4+2)*height R^(k*4) := by
  have hp : 1 ≤ height R^k := one_le_pow₀ (height_pos _)
  have hh : height (2^(A*height R^k)) ≤ (A+1)*height R^k := by
    rw [height,Nat.log_pow (by decide),Nat.add_mul,Nat.one_mul]
    omega
  have ht := Nat.pow_le_pow_left hh 4
  rw [mul_pow,← pow_mul (height R)] at ht
  have hu : 1 ≤ height R^(k*4) := one_le_pow₀ (height_pos _)
  rw [Nat.add_mul (60*(A+1)^4),Nat.mul_assoc 60]
  omega

theorem ModelTest.layers (e : ModelTest) : Grid.EveryLayer := by
  obtain ⟨A,k,h⟩ := e
  refine ⟨60*(A+1)^4+2,k*4,fun R =>
    ⟨2*(30*height (2^(A*height R^k))^4+1),by omega,measure k R,?_⟩⟩
  intro t G hs hd hr
  exact shared G (fun i => h R _ _ (hs i) (hd i) (hr i))

theorem claim_iff_addresses : Claim ↔ ModelTest :=
  ⟨fun h => of_menus (claim_iff_menus.mp h),
    fun h => Grid.claim_iff_every_layer.mpr h.layers⟩

end LogRank.Address
