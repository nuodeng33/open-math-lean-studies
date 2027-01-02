import FreeRowEliminate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FreeRow

/-- The signs of the two special insertions are normalized by their
    self-intersection numbers. N, m and Chow degree are suppressed by taking
    the direct sums over all degrees. -/
structure Table (U V H A R O : Type*)
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup R] [AddCommGroup O] where
  l : ℕ
  pos : 0 < l
  u : U →+ H
  v : V →+ H
  qu : H →+ U
  qv : H →+ V
  un : ∀ a, qu (u a) = a
  vn : ∀ b, qv (v b) = b
  -- Ordinary V-side terms are killed by both readings.
  splitV : ∀ y, ∃ b n, y = v b + n ∧ qu n = 0 ∧ qv n = 0
  coeff : H → ℕ → A
  head : A →+ R
  emit : ℕ → R →+ V
  -- This is the U-side expansion followed by integration in the x position.
  splitU : ∀ y, qv y = qv (u (qu y)) +
                      ∑ i ∈ Finset.range l, emit i (head (coeff y i))
  res : V →+ O
  onto : Function.Surjective res
  drop : ∀ i, 0 < i → i < l → ∀ a, res (emit i a) = 0

namespace Table

variable {U V H A R O : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup R] [AddCommGroup O]
    (t : Table U V H A R O)

def go : U →+ V := t.qv.comp t.u
def back : V →+ U := t.qu.comp t.v
def send : U →+ O := t.res.comp t.go

theorem readBack (y : H) : t.back (t.qv y) = t.qu y := by
  obtain ⟨b,n,rfl,a,h⟩ := t.splitV y
  rw [map_add, t.vn, h, add_zero, map_add t.qu, a, add_zero]
  rfl

theorem reverse (a : U) : t.back (t.go a) = a := by
  exact (t.readBack (t.u a)).trans (t.un a)

theorem oneColumn (y : H) :
    t.res (t.qv y) = t.send (t.qu y) + t.res (t.emit 0 (t.head (t.coeff y 0))) := by
  rw [t.splitU, map_add, map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr t.pos)]
  · rfl
  · intro i hi hne
    exact t.drop i (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hi) _

end Table
end FreeRow
