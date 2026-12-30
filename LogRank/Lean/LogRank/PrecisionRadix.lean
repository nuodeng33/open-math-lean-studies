module

public import LogRank.MatchScaleGrade
public import LogRank.SlopeParams

/-! Use a perfect power for the alphabet base. Increasing the
initial parameter absorbs each fixed length factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Precision

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000


def exponent (p : ℕ) := 120*(2*(34627200*p)+2)

structure Radix (p B L : ℕ) : Prop where
  power : L^120 = B
  room : MatchScale.Room 1920 (exponent p) L

private theorem depth_bound {q : ℕ} (hq : 1 ≤ q) :
    MatchScale.height d (exponent (120*q)) ≤ MatchScale.height d (exponent 120)*q := by
  unfold MatchScale.height exponent
  rw [Nat.mul_assoc,Nat.add_mul (_+_) 2, Nat.add_mul _ (4*d),Nat.mul_assoc 4 d]
  apply Nat.mul_le_mul_left
  have hh := Nat.le_mul_of_pos_right d hq
  omega

private theorem feasible_for {T : ℕ} (hT : MatchScale.height 1920 (exponent 120) ≤ T) :
    ∃ n, ∀ (q s B : ℕ), n ≤ q → Parameters (120*q) s B → Radix (120*q) B (s^q) := by
  refine ⟨max 100000000 (2^T),?_⟩
  intro q s B hq hp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  have hs : q ≤ s := le_trans (by omega : q ≤ 120*q)
    (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hp.scale)
  refine ⟨?_,by decide,?_,?_⟩
  · rw [hp.power,← pow_mul,Nat.mul_comm q]
  · exact le_trans (by omega : (2*1920+28)*1920+16 ≤ s) (Nat.le_self_pow (by omega) _)
  · have hh := (depth_bound (d := 1920) (by omega : 1 ≤ q)).trans
      (Nat.mul_le_mul_right _ hT)
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (h₂.trans hs) _

theorem radix :
    ∃ n, ∀ (q s B : ℕ), n ≤ q → Parameters (120*q) s B → Radix (120*q) B (s^q) :=
  feasible_for le_rfl

theorem Radix.higher (h : Radix p B L) (ha : 1 ≤ a) :
    MatchScale.Room 1920 (exponent p) (L^a) := by
  have hh : L ≤ L^a := Nat.le_self_pow (by omega) _
  exact ⟨h.room.order,h.room.base.trans hh,h.room.depth.trans hh⟩

theorem Radix.precision (h : Radix p B L) (a : ℕ) :
    (B^a)^16 = (L^a)^1920 := by
  rw [← h.power,← pow_mul,← pow_mul,← pow_mul]
  ring

end LogRank.Precision
