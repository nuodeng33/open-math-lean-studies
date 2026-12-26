module

public import RankCompetition.TR05.FanStrong
public import RankCompetition.TR05.FanReserve

/-!
A quantitative estimate allowing arbitrary numbers of factors,
with the correct exponential dependence on the height.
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

variable {a b c h m j k l : ℕ}

theorem Chance.mono (hh : Chance h m) (ha : a ≤ h) : Chance a m :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 3))) hh

theorem reserve_mono (h : a ≤ b) : reserve a ≤ reserve b := by
  unfold reserve cost
  gcongr

def form (x y : ℕ) := 4*x^3 + 12*x^2*y + x*y^2 + 2*y^3

theorem scaled (x y : ℕ) : y^3 * reserve x = form (y*x) y := by
  unfold reserve cost form
  ring

theorem scale_reserve (hx : a ≤ b) (hy : a*j ≤ b*h) :
    a^3 * reserve j ≤ b^3 * reserve h := by
  rw [scaled,scaled]
  unfold form
  gcongr

theorem raised (hh : Chance (reserve h) m)
    (ha : 0 < a) (hab : a ≤ b) (hj : a*j ≤ b*h)
    (hw : b^9 * 49^k ≤ a^9 * 64^k) :
    Chance (reserve j) (m+k) := by
  unfold Chance at *
  have he : a^9 > 0 := pow_pos ha _
  apply lt_of_mul_lt_mul_left _ he.le
  have ht := Nat.pow_le_pow_left (scale_reserve hab hj) 3
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at ht
  calc
    _ = a^9 * (reserve j)^3 * (16^6 * 49^m * 49^k) := by rw [pow_add]; ring
    _ ≤ b^9 * (reserve h)^3 * (16^6 * 49^m * 49^k) := Nat.mul_le_mul_right _ ht
    _ = (b^9 * 49^k) * ((reserve h)^3 * 16^6 * 49^m) := by ring
    _ ≤ (a^9 * 64^k) * ((reserve h)^3 * 16^6 * 49^m) := Nat.mul_le_mul_right _ hw
    _ < (a^9 * 64^k) * 64^m := Nat.mul_lt_mul_of_pos_left hh (by positivity)
    _ = a^9 * 64^(m+k) := by rw [pow_add];ring

set_option exponentiation.threshold 300 in
theorem start (l : ℕ) : Chance (reserve ((267+27*l)*2^l)) (267+27*l) := by
  induction l with
  | zero => unfold Chance reserve cost;decide
  | succ i ih =>
    rw [Nat.mul_add, Nat.mul_one, ← add_assoc]
    apply raised (a:=9) (b:=20) ih (by decide) (by decide) _ (by decide)
    rw [pow_succ]
    nlinarith only [Nat.zero_le (2^i),Nat.zero_le (i*2^i)]

theorem binary_bound (hm : 267+27*l ≤ m) (hh : h ≤ m*2^l) :
    Chance (reserve h) m := by
  suffices Chance (reserve (m*2^l)) m from this.mono (reserve_mono hh)
  clear hh
  induction m, hm using Nat.le_induction with
  | base => exact start l
  | succ i hi ih =>
    apply raised (a:=64) (b:=65) ih (by decide) (by decide) _ (by decide)
    nlinarith only [Nat.mul_le_mul_right (2^l) (show 64 ≤ i by omega)]

end RankCompetition.TR05.Fan
