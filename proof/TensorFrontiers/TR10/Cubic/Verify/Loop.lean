module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic

/-! Finite universal quantification and integer sums by kernel reduction.
The two loop bodies use natural numbers only for the traversal. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR10.Cubic.Verify

variable {s : ℕ}

def each (f : Fin s → Bool) (k : ℕ) : Bool :=
  if h : k < s then f ⟨k, h⟩ else true

def block (f : Fin s → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => block f lo n && each f (lo+n)

theorem block_iff {f : Fin s → Bool} {lo len : ℕ} :
    block f lo len = true ↔ ∀ i : Fin s, lo ≤ i.val → i.val < lo+len → f i = true := by
  induction len with
  | zero => simp [block]; intro i; omega
  | succ n ih =>
    rw [block, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,hi⟩ ⟨j,hj⟩ hlo hup
      change lo ≤ j at hlo
      change j < lo + (n+1) at hup
      by_cases e : j = lo + n
      · subst j
        simpa only [each, dite_eq_left hj] using hi
      exact h ⟨j,hj⟩ hlo (show j < _ by omega)
    intro h
    refine ⟨fun i hl hu => h i hl (by omega),?_⟩
    unfold each
    split
    · exact h _ (by simp) (by simp)
    rfl

theorem block_join {f : Fin s → Bool} {lo a b : ℕ} (u : block f lo a = true)
    (v : block f (lo+a) b = true) : block f lo (a+b) = true := by
  rw [block_iff] at *
  intro i hlo hu
  by_cases h : i.val < lo+a
  · exact u _ hlo h
  exact v i (by omega) (by omega)

theorem all_checked {f : Fin s → Bool} (h : block f 0 s = true) : ∀ i, f i = true :=
  fun i => block_iff.mp h i (Nat.zero_le _) (by simp)

def item (g : Fin s → ℤ) (k : ℕ) : ℤ :=
  if h : k < s then g ⟨k, h⟩ else 0

def subtotal (g : Fin s → ℤ) (lo : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => subtotal g lo n + item g (lo+n)

theorem subtotal_join {g : Fin s → ℤ} {lo a b : ℕ} {x y : ℤ}
    (u : subtotal g lo a = x) (v : subtotal g (lo+a) b = y) :
    subtotal g lo (a+b) = x+y := by
  subst x y
  induction b with
  | zero => simp [subtotal]
  | succ b ih =>
    rw [← Nat.add_assoc a b 1, subtotal, ih, subtotal, add_assoc, Nat.add_assoc lo]

theorem total_checked {g : Fin s → ℤ} {x : ℤ} (h : subtotal g 0 s = x) :
    (∑ i, g i) = x := by
  have aux (n : ℕ) (hn : n ≤ s) :
      subtotal g 0 n = ∑ i : Fin n, g (i.castLE hn) := by
    induction n with
    | zero => simp [subtotal]
    | succ n ih =>
      rw [subtotal, ih (by omega), Fin.sum_univ_castSucc, Nat.zero_add, item,
        dite_eq_left (show n < s by omega)]
      rfl
  simpa using (aux s le_rfl).symm.trans h

end TensorFrontiers.TR10.Cubic.Verify
