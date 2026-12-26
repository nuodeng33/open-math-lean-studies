module

public import TensorFrontiers.TR10.Cubic.Graph.Bits

/-! Adjacency and local edge masks from lists of incident labels. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TensorFrontiers.TR10.Cubic.Normalize

namespace TensorFrontiers.TR10.Cubic.Graph

variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n}
  {inc : Fin n → List (Fin m)} {adj : Fin n → ℕ} {p : Fin m → Fin n → ℂ}
  {S : Finset (Fin m)} {i j : Fin n}

def quad (a b c d : Fin n) : ℕ := (bit a ||| bit b) ||| (bit c ||| bit d)

@[simp] theorem has_quad {a b c d v : Fin n} :
    has (quad a b c d) v ↔ a = v ∨ b = v ∨ c = v ∨ d = v := by
  simp [quad, or_assoc]

def mask (F : Fin m → Fin 4 → Fin n) (t : Fin m) : ℕ :=
  quad (F t 0) (F t 1) (F t 2) (F t 3)

theorem has_mask (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i) (t : Fin m) (j : Fin n) :
    has (mask F t) j ↔ p t j ≠ 0 := by
  rw [mask, has_quad, hp]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨⟨k,hk⟩,h⟩
    match k with
    | 0 => exact .inl h
    | 1 => exact .inr (.inl h)
    | 2 => exact .inr (.inr (.inl h))
    | 3 => exact .inr (.inr (.inr h))
    | k+4 => omega

/-- Independently validate one closed neighborhood against all
tetrahedra of the supplied incidence list. -/
def adjCheck (F : Fin m → Fin 4 → Fin n) (inc : Fin n → List (Fin m))
    (adj : Fin n → ℕ) (i : Fin n) : Bool :=
  adj i == combine (mask F) (inc i)

theorem shares_iff (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (i j : Fin n) : shares p i j ↔ (adj i).testBit j.val = true := by
  change shares p i j ↔ has (adj i) j
  rw [show adj i = combine (mask F) (inc i) from beq_iff_eq.mp (ha i), has_combine]
  simp only [hinc, has_mask hp, shares]

/-- The mask of all neighbors paired with j on the star of i. -/
def pairMask (F : Fin m → Fin 4 → Fin n) (inc : Fin n → List (Fin m))
    (i j : Fin n) : ℕ :=
  combine (fun t => if (mask F t &&& bit j) == bit j then mask F t else 0) (inc i)

theorem and_bit_iff {x : ℕ} {i : Fin n} : (x &&& bit i) = bit i ↔ has x i := by
  constructor
  · intro h
    exact (has_and.mp (show has (x &&& bit i) i by rw [h]; simp)).1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases he : i.val = k
    · subst k
      have hb : has (bit i) i := by simp
      unfold has at *
      simp [h, hb]
    · simp [bit, Nat.one_shiftLeft, he]

theorem paired_iff (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (j k : Fin n) : pairedOn p S j k ↔ has (pairMask F inc i j) k := by
  rw [pairedOn, pairMask, has_combine]
  simp only [hs, hinc, beq_iff_eq, and_bit_iff, has_mask hp]
  apply exists_congr
  intro t
  by_cases h : p t j ≠ 0
  · simp [h, has_mask hp]
  · simp [h]

end TensorFrontiers.TR10.Cubic.Graph
