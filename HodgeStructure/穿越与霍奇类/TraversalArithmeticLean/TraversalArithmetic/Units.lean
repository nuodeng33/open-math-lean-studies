import TraversalArithmetic.Additive

namespace TraversalArithmetic

open Finset

variable {n : ℕ} [Fact (1 < n)]

def Digit (x : ZMod n) : Bit := ↑x.val

theorem residue_step (hn : n % 2 = 1) (x : ZMod n) :
    Digit x + Digit (x-1) = 1 + (if x=0 then 1 else 0) := by
  by_cases h : x = 0
  · subst x
    unfold Digit
    rw [zero_sub, ZMod.val_neg_of_ne_zero, ZMod.val_one, ZMod.val_zero, Nat.cast_zero,
      ite_eq_left_iff.mpr (fun h' => False.elim (h' rfl))]
    have he : ((n-1 : ℕ) : Bit) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    rw [he,zero_add,bit_twice]
  have hx : 1 ≤ x.val := ZMod.val_pos.mpr h
  unfold Digit
  rw [ZMod.val_sub (by rwa [ZMod.val_one] : (1 : ZMod n).val ≤ x.val),ZMod.val_one,
    Nat.cast_sub hx, Nat.cast_one,ite_eq_right h, add_zero, ← add_sub_assoc, bit_twice]
  decide

theorem unit_step (hn : n%2=1) (u : (ZMod n)ˣ) (y : ZMod n) :
    Digit ((u : ZMod n)*y) + Digit ((u : ZMod n)*(y-Units.val (u⁻¹))) = 1 + (if y=0 then 1 else 0) := by
  rw [mul_sub,Units.mul_inv,residue_step hn]
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]

def inverseLabel (a : I → (ZMod n)ˣ) (i : I) : ZMod n := ↑(a i)⁻¹

theorem repeated_units (hn : n%2=1) (a : I → (ZMod n)ˣ) (hI : 1 < Fintype.card I)
    (e : Bit) (he : ∀ y : ZMod n, y ≠ 0 → ∑ i, Digit ((a i : ZMod n)*y) = e) :
    Repeated (inverseLabel a) (↑(Fintype.card I)+e+1) := by
  refine partner (inverseLabel a) (fun i y => Digit ((a i : ZMod n)*y)) hI (fun i => unit_step hn (a i)) e ?_
  intro y
  split
  · rename_i hy
    subst y
    simp [Digit]
  · exact he y ‹_›

omit [Fact (1 < n)] [Fintype I] [DecidableEq I] in
theorem inverse_apart (a : I → (ZMod n)ˣ)
    (ha : Apart (fun i => (a i : ZMod n))) : Apart (inverseLabel a) := by
  intro i j h
  apply ha i j
  unfold inverseLabel at h
  rcases h with h | h
  · exact Or.inl (congrArg Units.val (inv_injective (Units.ext h)))
  · have he : (a i)⁻¹ = (-a j)⁻¹ := by
      apply Units.ext
      simpa using h
    exact Or.inr (congrArg Units.val (inv_injective he))

end TraversalArithmetic
