import IsoInsert
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

namespace IsoInsert
open Finset
noncomputable section

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {d : ℕ}

abbrev Box (R : Type*) (d : ℕ) := (Bool × Fin d) → R

def cross (x y : Box R d) := ∑ i, x i * y (!i.1,i.2)
def squares (x : Box R d) := ∑ i, x (true,i) * x (false,i)
def unit (R : Type*) [CommRing R] (i : Bool × Fin d) : Box R d :=
  fun j => if i = j then 1 else 0

theorem cross_zero (x : Box R d) : cross x 0 = 0 := by simp [cross]
theorem zero_cross (x : Box R d) : cross 0 x = 0 := by simp [cross]

theorem cross_scalar (x y : Box R d) (r : R) : cross x (r • y) = r * cross x y := by
  simp only [cross,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem unit_iso (R : Type*) [CommRing R] (i : Bool × Fin d) :
    squares (unit R i) = 0 := by
  obtain ⟨b,j⟩ := i
  cases b <;> simp [squares,unit]

theorem unit_pair (R : Type*) [CommRing R] (i j : Bool × Fin d) :
    cross (unit R i) (unit R (!j.1,j.2)) = if i = j then 1 else 0 := by
  unfold cross
  rw [sum_eq_single i]
  · obtain ⟨b,l⟩ := i
    obtain ⟨c,u⟩ := j
    cases b <;> cases c <;> simp [unit,eq_comm]
  · intro z _ ne
    simp [unit,ne.symm]
  · simp

omit [Fintype I] in
theorem chosen (R : Type*) [CommRing R] (e : I ↪ Bool × Fin d) :
    Dual cross (fun i => unit R (e i)) (fun i => unit R (!(e i).1,(e i).2)) := by
  intro i j
  rw [unit_pair]
  simp

theorem many [Nonempty I] (hd : Fintype.card I ≤ 2*d) :
    ∃ v w : Bigger I → Plane (Box R d) R,
      Dual (polar cross) v w ∧ (∀ i, quad squares (v i) = 0) ∧
      quad squares (∑ i, v i) = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Bool × Fin d) by simpa using hd)
  obtain ⟨a⟩ := ‹Nonempty I›
  let v := fun i => unit R (e i)
  let t := 1 + squares (∑ j, v j)
  have hh : squares (0 : Box R d) = 0 := by simp [squares]
  exact ⟨extend v a t,probe (fun i => unit R (!(e i).1,(e i).2)) a t,
    preserved (chosen R e) cross_zero zero_cross cross_scalar a t,
    each hh (fun i => unit_iso _ _) a t,sum_zero v a squares⟩

end
end IsoInsert
