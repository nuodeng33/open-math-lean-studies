import KSFinalRmParam
import Mathlib.Data.Fintype.Prod

namespace KSFinal
namespace RealPairs

abbrev Line := Fin 2
abbrev Cell := Line × Line
abbrev Grid := Cell × Cell

def exchange (x : Grid) : Grid := ((x.1.1,x.2.2),(x.2.1,x.1.2))

theorem twice (x : Grid) : exchange (exchange x) = x := rfl

variable {K : Type*} [Field K]

def alt (a b : Line) : K := (b.val : K) - a.val

def form (x y : Cell) : K := alt x.1 y.1 * alt x.2 y.2

def four (x y : Grid) : K :=
  alt x.1.1 y.1.1 * alt x.1.2 y.2.2 * alt x.2.1 y.2.1 * alt x.2.2 y.1.2

def dualForm (x y : Grid) : K := form x.1 y.1 * form x.2 y.2

theorem switch_coeff (x y : Grid) :
    four (K := K) x y = dualForm (exchange x) y := by
  unfold four dualForm form exchange
  dsimp
  ring

def reverseCell (a : Cell) : Cell := (1-a.1,1-a.2)
def reverseGrid (x : Grid) : Grid := (reverseCell x.1, reverseCell x.2)

theorem reversed_alt (a b : Line) :
    alt (K := K) a (1-b) * alt (K := K) b (1-b) =
      if a = b then (1:K) else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [alt]

theorem reversed_cell (a b : Cell) :
    form (K := K) a (reverseCell b) * form b (reverseCell b) =
      if a = b then (1:K) else 0 := by
  unfold form reverseCell
  dsimp
  rw [mul_mul_mul_comm,reversed_alt,reversed_alt]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

theorem reversed_grid (a b : Grid) :
    dualForm (K := K) a (reverseGrid b) * dualForm b (reverseGrid b) =
      if a = b then (1:K) else 0 := by
  unfold dualForm reverseGrid
  dsimp
  rw [mul_mul_mul_comm,reversed_cell,reversed_cell]
  by_cases e : a.1 = b.1
  · by_cases f : a.2 = b.2
    · rw [ite_eq_left e, ite_eq_left f, ite_eq_left (Prod.ext e f), one_mul]
    · rw [ite_eq_right f, ite_eq_right (fun h => f (congrArg Prod.snd h)), mul_zero]
  · rw [ite_eq_right e, ite_eq_right (fun h => e (congrArg Prod.fst h)), zero_mul]

theorem recover_switch (x y : Grid) :
    four (K := K) x (reverseGrid y) * dualForm y (reverseGrid y) =
      if exchange x = y then (1:K) else 0 := by
  rw [switch_coeff, reversed_grid]

theorem recover_sum (f : Grid → K) (x : Grid) :
    (∑ y, four x (reverseGrid y) * dualForm y (reverseGrid y) * f y) =
      f (exchange x) := by
  simp [recover_switch]

theorem recover_twice (f : Grid → K) (x : Grid) :
    (∑ y, four x (reverseGrid y) * dualForm y (reverseGrid y) *
      (∑ t, four y (reverseGrid t) * dualForm t (reverseGrid t) * f t)) = f x := by
  simp only [recover_sum, twice]

end RealPairs
end KSFinal
