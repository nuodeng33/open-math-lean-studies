import KSFullWitnesses

namespace KSKoszul
open Finset

/-- Cochain restriction maps with the elementary coface identities.
Only the first p+2 entries at level p are used. -/
structure Nerve (A : Atlas) where
  r : ∀ p : ℕ, ℕ → A.Row p →+ A.Row (p+1)
  face : ∀ p i j : ℕ, i ≤ j → j ≤ p+1 → ∀ x,
      r (p+1) (j+1) (r p i x) = r (p+1) i (r p j x)
  chain : ∀ p i : ℕ, i ≤ p+1 → ∀ x, A.vertical (p+1) (r p i x) = r p i (A.vertical p x)
  preserve : ∀ p i : ℕ, i ≤ p+1 → ∀ n (x : A.Row p), (∀ k, Pure n (x k)) →
      ∀ k, Pure n (r p i x k)

namespace Nerve
variable {A : Atlas} (N : Nerve A)

def alt (p i : ℕ) : A.Row p →+ A.Row (p+1) :=
  if i % 2 = 0 then N.r p i else -(N.r p i)

theorem opposite (p i j : ℕ) (h : i ≤ j) (e : j ≤ p+1) (x : A.Row p) :
    N.alt (p+1) (j+1) (N.alt p i x) = -N.alt (p+1) i (N.alt p j x) := by
  have z := N.face p i j h e x
  unfold alt
  split_ifs <;> first | omega | simp only [AddMonoidHom.neg_apply,map_neg,z,neg_neg]

def slice (p n : ℕ) : A.Row p →+ A.Row (p+1) :=
  ∑ i ∈ range n, N.alt p i

theorem succ (p n : ℕ) : N.slice p (n+1) = N.slice p n + N.alt p n :=
  sum_range_succ _ _

theorem applySlice (p n : ℕ) (x : A.Row p) :
    N.slice p n x = ∑ i ∈ range n, N.alt p i x := by
  induction n with
  | zero => simp [slice]
  | succ n ih => rw [N.succ,AddMonoidHom.add_apply,sum_range_succ,ih]

theorem sumOpposite (p n : ℕ) (h : n ≤ p+1) (x : A.Row p) :
    N.alt (p+1) (n+1) (N.slice p (n+1) x) = -N.slice (p+1) (n+1) (N.alt p n x) := by
  simp only [applySlice,map_sum,←sum_neg_distrib]
  exact sum_congr rfl (fun i hi => N.opposite p i n (by have := mem_range.mp hi; omega) h x)

theorem pairCancel (p n : ℕ) (h : n ≤ p+2) (x : A.Row p) :
    N.slice (p+1) (n+1) (N.slice p n x) = 0 := by
  induction n with
  | zero => simp [slice]
  | succ n ih =>
    rw [N.succ (p+1),AddMonoidHom.add_apply,N.sumOpposite p n (by omega)]
    conv_lhs =>
      lhs
      rw [N.succ p,AddMonoidHom.add_apply,map_add,ih (by omega),zero_add]
    rw [add_neg_cancel]

def horizontal (p : ℕ) := N.slice p (p+2)

theorem pairZero (p : ℕ) (x : A.Row p) :
    N.horizontal (p+1) (N.horizontal p x) = 0 :=
  N.pairCancel p _ le_rfl _

end Nerve
end KSKoszul
