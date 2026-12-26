module

public import RankCompetition.TR05.FanChance
public import RankCompetition.TR05.FanStretch

/-!
For comparable long modes either alphabet evaluation applies
or an explicit fourth power controls the whole tail height.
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

open Confluence.Band Alphabet

variable {a b h m j k l : ℕ}

def fourth (b : ℕ) := 1024*b^4

theorem fourth_mono (he : a*j ≤ b*h) : a^4 * fourth j ≤ b^4 * fourth h := by
  have hw := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left he 4)
  rw [mul_pow,mul_pow] at hw
  unfold fourth
  rw [mul_left_comm _ 1024,mul_left_comm (b^4) 1024]
  exact hw

set_option exponentiation.threshold 1300 in
theorem fourth_start (l : ℕ) :
    Chance (reserve (fourth ((1276+105*l)*2^l))) (1276+105*l) := by
  induction l with
  | zero => unfold Chance reserve cost fourth;decide
  | succ i ih =>
    rw [Nat.mul_add,Nat.mul_one,← add_assoc]
    apply raised (a:=6^4) (b:=13^4) ih (by decide) (by decide) _ (by decide)
    apply fourth_mono
    rw [pow_succ]
    nlinarith only [Nat.zero_le (2^i),Nat.zero_le (i*2^i)]

theorem fourth_bound (hm : 1276+105*l ≤ m) :
    Chance (reserve (fourth (m*2^l))) m := by
  induction m, hm using Nat.le_induction with
  | base => exact fourth_start l
  | succ i hi ih =>
    apply raised (a:=256^4) (b:=257^4) ih (by decide) (by decide) _ (by decide)
    apply fourth_mono
    nlinarith only [Nat.mul_le_mul_right (2^l) (show 256 ≤ i by omega)]

theorem from_ratio (p : Full n) (hn : ∀ i, 2 ≤ n i)
    (hm : 1276+105*l ≤ S.card)
    (ht : 13 ≤ (available n S a).card)
    (hh : height n S ≤ S.card*2^l*a) :
    Supply p S (reserve (height n S)) := by
  let b := S.card*2^l
  have hp : 1 ≤ b := (show 0 < b from Nat.mul_pos (by omega) (by positivity))
  by_cases ha : 1024*b^3 ≤ a
  · exact stretch p hp ha ht (by have := Bundles.tall hn S;omega) hh
  have he : height n S ≤ fourth b := calc
    _ ≤ b*a := hh
    _ ≤ b*(1024*b^3) := Nat.mul_le_mul_left _ (le_of_not_ge ha)
    _ = fourth b := by unfold fourth;ring
  exact strong p hn ((fourth_bound hm).mono (reserve_mono he))

end RankCompetition.TR05.Fan
