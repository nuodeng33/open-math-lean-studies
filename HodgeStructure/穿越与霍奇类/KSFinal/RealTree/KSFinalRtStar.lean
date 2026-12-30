import KSFinalRtPacking
import Mathlib.Algebra.BigOperators.Fin

namespace KSFinal
namespace RealTree

open RealPairs

variable {K : Type*} [Field K]

/-- Send one missing corner into three slots on the star. -/
def addMiddle (f : Cell → K) (x y z : Cell) : K :=
  alt x.2 y.2 * alt z.1 y.1 * f (x.1,z.2)

def dropMiddle (F : Cell → Cell → Cell → K) (u : Cell) : K :=
  (F (u.1,0) (1,1) (0,u.2) - F (u.1,1) (1,0) (0,u.2) -
    F (u.1,0) (0,1) (1,u.2) + F (u.1,1) (0,0) (1,u.2)) / 4

theorem retract [CharZero K] (f : Cell → K) : dropMiddle (addMiddle f) = f := by
  funext s
  norm_num [dropMiddle, addMiddle, alt]
  ring

theorem addMiddle_injective [CharZero K] :
    Function.Injective (addMiddle (K := K)) := by
  intro f g h
  have e := congrArg dropMiddle h
  rwa [retract,retract] at e

theorem middle_to_rectangle (x y z t : Cell) :
    addMiddle (fun s => form (K := K) s t) x y z = four (x,z) (t,y) := by
  simp [form,addMiddle,four]
  ring

theorem star_recover (x y z t : Cell) :
    addMiddle (fun s => form (K := K) s (reverseCell t)) x (reverseCell y) z *
        dualForm (t,y) (reverseGrid (t,y)) =
      if exchange (x,z) = (t,y) then (1:K) else 0 := by
  rw [middle_to_rectangle]
  exact recover_switch (K := K) (x,z) (t,y)

/-- One nonzero standard determinant entry suffices to normalize
the two integrations in the contraction of a three-vertex triangle. -/
def through (a b : Line) : K :=
  ∑ i : Line, ∑ j : Line, alt (K := K) a i * alt j b * alt i j

theorem through_eq (a b : Line) :
    through (K := K) a b = -alt a b := by
  fin_cases a <;> fin_cases b <;> norm_num [through,alt,Line,Fin.sum_univ_succ]

def triangle (x y z t : Cell) : K :=
  (∑ i : Line, ∑ j : Line, alt (K := K) i j * alt i j) *
  through z.2 t.2 * alt x.1 t.1 * alt x.2 y.2 * alt z.1 y.1

theorem triangle_coefficient (x y z t : Cell) :
    triangle (K := K) x y z t = -2 * four (x,z) (t,y) := by
  have tr : (∑ i : Line, ∑ j : Line, alt (K := K) i j * alt i j) = 2 := by
    norm_num [alt,Line,Fin.sum_univ_succ]
  rw [triangle,tr,through_eq]
  unfold four
  dsimp
  ring

end RealTree
end KSFinal
