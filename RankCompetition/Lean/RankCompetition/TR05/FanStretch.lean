module

public import RankCompetition.TR05.FanLarge

/-!
Allow arbitrary small outliers. Thirteen modes at least as large
as a threshold suffice if the total tail height is bounded by the
threshold times a factor of smaller cubic growth.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

open Confluence.Band
namespace Alphabet
variable {a b : ℕ}

theorem stretch (p : Full n) (hb : 1 ≤ b) (ha : 1024*b^3 ≤ a)
    (ht : 13 ≤ (available n S a).card)
    (hl : 2 ≤ height n S) (hh : height n S ≤ b*a) :
    Supply p S (reserve (height n S)) := by
  let q := a/2
  have hp : 1 ≤ b^3 := one_le_pow₀ hb
  have hq : 13 ≤ q := by unfold q;omega
  have h₁ : a ≤ 3*q := by unfold q;omega
  have h₂ : 12*(3*b)^3 ≤ q := by
    rw [mul_pow,← mul_assoc]
    unfold q
    omega
  have hm : height n S ≤ 3*b*q :=
    hh.trans ((Nat.mul_le_mul_left b h₁).trans (by ring_nf;exact le_rfl))
  refine via_prime (k:=3) p hq
    (ht.trans (card_le_card (lower (by unfold q;omega)))) ?_
  calc
    _ ≤ 12 * height n S ^ 3 := reserve_le hl
    _ ≤ 12 * (3*b*q)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = (12*(3*b)^3)*q^3 := by ring
    _ ≤ q*q^3 := Nat.mul_le_mul_right _ h₂
    _ = q^(3+1) := by ring

theorem bounded {S : Finset (Fin d)} (hm : ∀ j ∈ S, n j ≤ b*a + 1) :
    height n S ≤ S.card*b*a := by
  rw [mul_assoc,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => Nat.sub_le_iff_le_add.mpr (hm j hj)

end Alphabet

end RankCompetition.TR05.Fan
