module

public import LogRank.UnitPartition

/-! Equivalence using only simultaneous bit patterns on same-color
cells. Neither side's ordinary shattering dimension is restricted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable [Fintype X] [Fintype Y]

def SmallFit (f : X → Y → Bool) (b : Bool) (t : ℕ) :=
  ∃ m ≤ 2^t, ∃ (U : X → Fin m → Bool) (V : Y → Fin m → Bool),
    Fit f b U V ∧ Dim (together f b U V) t

theorem of_protocol (hc : Computes f h) (b : Bool) : SmallFit f b (h+1) := by
  obtain ⟨P,rfl,hp⟩ := hc
  obtain ⟨U,V,he,hv⟩ := (units P b hp).paired
  exact ⟨_,Nat.pow_le_pow_right (by decide) (Nat.le_succ _),U,V,he,fun D hD =>
    (hv D hD).trans (Nat.succ_pos _)⟩

theorem bound (h : m ≤ 2^d) : fee m d ≤ (d+2)^3 := by
  have h₁ := (height_succ m).trans (Nat.add_le_add_right (height_mono h) 1)
  rw [show height (2^d) = d + 1 by rw [height,Nat.log_pow (by decide)]] at h₁
  apply (Nat.mul_le_mul h₁ (Nat.add_le_add_right (Nat.mul_le_mul_right d h₁) 1)).trans
  nlinarith only [Nat.zero_le d, Nat.zero_le (d^2)]

theorem SmallFit.cover (h : SmallFit f b d) : Covers f b (2^((d+2)^3)) := by
  obtain ⟨m,hm,U,V,he,hv⟩ := h
  exact Price.cover ⟨m,d,bound hm,together f b U V,consistent _ _ _ _,he.guards,hv⟩

def PairedTest :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool) (b : Bool),
    SmallFit f b (A * height (bitMatrix f).rank ^ p + 1)

theorem claim_iff_paired : Claim ↔ PairedTest := by
  constructor
  · intro h
    obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
    exact ⟨A,p,fun X Y _ _ f b => of_protocol (hp X Y f) b⟩
  rintro ⟨A,p,h⟩
  apply claim_iff_covers.mpr
  refine ⟨(A+3)^3,p*3,fun X Y _ _ f b => (h X Y f b).cover.mono ?_⟩
  rw [pow_mul (height _),← mul_pow]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_left
  have hu := Nat.one_le_pow p (height _) (height_pos (bitMatrix f).rank)
  rw [Nat.add_mul]
  omega

end LogRank.Literals
