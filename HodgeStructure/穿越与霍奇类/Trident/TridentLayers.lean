import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace Cross

-- K is the group of virtual objects, C the integral cycle groups,
-- B the rational Chow ring. Separate graded components can all map into B.
structure Layers (K B : Type*) [Zero B] (C : ℕ → Type*) [∀ i, Zero (C i)] where
  F : ℕ → K → Prop
  ch : ℕ → K → B
  rat : ∀ i, C i → B
  rat_zero : ∀ i, rat i 0 = 0
  full : ∀ x, F 0 x
  head : ∀ i x, F i x →
    ∃ z : C i, rat i z = ch i x ∧ (z = 0 → F (i+1) x)

variable {K B : Type*} [Zero B] {C : ℕ → Type*} [∀ i, Zero (C i)]
variable (L : Layers K B C)

theorem reach (n : ℕ) (x : K)
    (free : ∀ i < n, Function.Injective (L.rat i))
    (low : ∀ i < n, L.ch i x = 0) : L.F n x := by
  induction n with
  | zero => exact L.full x
  | succ m ih =>
    have hm := ih (fun i h => free i (Nat.lt_succ_of_lt h))
      (fun i h => low i (Nat.lt_succ_of_lt h))
    obtain ⟨z,h,hnext⟩ := L.head m x hm
    exact hnext (free m (Nat.lt_succ_self m)
      ((h.trans (low m (Nat.lt_succ_self m))).trans (L.rat_zero m).symm))

theorem integral_head (n : ℕ) (x : K)
    (free : ∀ i < n, Function.Injective (L.rat i))
    (low : ∀ i < n, L.ch i x = 0) :
    ∃ z : C n, L.rat n z = L.ch n x := by
  obtain ⟨z,h,_⟩ := L.head n x (reach L n x free low)
  exact ⟨z,h⟩

end Cross
