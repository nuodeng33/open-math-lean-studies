import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
namespace BettiPower
open Real

def box (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨⌊m * Int.fract x⌋₊, (Nat.floor_lt
    (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg x))).mpr
      ((mul_lt_mul_of_pos_left (Int.fract_lt_one x)
        (Nat.cast_pos.mpr hm : (0:ℝ) < m)).trans_eq (mul_one _))⟩

theorem width {m : ℕ} {hm : 0 < m} {x y : ℝ} (h : box m hm x = box m hm y) :
    m * |Int.fract x - Int.fract y| < (1:ℝ) := by
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg y))
  have ax := Nat.lt_floor_add_one ((m : ℝ) * Int.fract x)
  have ay := Nat.lt_floor_add_one ((m : ℝ) * Int.fract y)
  have he := congrArg Fin.val h
  change ⌊m * Int.fract x⌋₊ = ⌊m * Int.fract y⌋₊ at he
  rw [he] at hx ax
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),← abs_mul,mul_sub,abs_lt]
  constructor <;> linarith

variable {I J : Type*} [Fintype I] (F : J → I → ℝ)

def value (q : I → ℤ) (j : J) := ∑ i, (q i : ℝ) * F j i

def gap (q : I → ℤ) (p : J → ℤ) (j : J) := value F q j - p j

theorem difference (x y : I → ℤ) (j : J) :
    gap F (x-y) (fun k => ⌊value F x k⌋ - ⌊value F y k⌋) j =
        Int.fract (value F x j) - Int.fract (value F y j) := by
  have h : value F (x-y) j = value F x j - value F y j := by
    simp only [value,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [gap,h,Int.cast_sub]
  linarith [Int.fract_add_floor (value F x j),Int.fract_add_floor (value F y j)]

theorem mirror (q : I → ℤ) (p : J → ℤ) (j : J) : gap F (-q) (-p) j = - gap F q p j := by
  simp only [gap,value,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  ring

end BettiPower
