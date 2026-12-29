module

public import RankCompetition.TR05.JetTerminalScalarData

/-!
Lay the first column out in forward order and the remaining columns in reverse order.
Reserve the last position for the additional scalar.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical

namespace RankCompetition.TR05.Jet.Terminal.Weight

structure Layout (N r : ℕ) where
  len : Option (Fin r) → ℕ
  pos : ∀ a, 1 ≤ len a
  size : (∑ a, len a) < N

namespace Layout

variable {N r k : ℕ} (P : Layout N r)

def start (j : ℕ) : ℕ :=
  P.len none + ∑ i : Fin r, if i.val < j then P.len (some i) else 0

def last (a : Fin r) : ℕ := P.start (a.val + 1) - 1

def gap (a : Fin r) : ℕ := N - 1 - P.last a

theorem start_zero : P.start 0 = P.len none := by simp [start]

theorem start_step (a : Fin r) :
    P.start (a.val + 1) = P.start a.val + P.len (some a) := by
  have h (i : Fin r) : (if i.val < a.val + 1 then P.len (some i) else 0) =
      (if i.val < a.val then P.len (some i) else 0) +
      (if i = a then P.len (some a) else 0) := by
    by_cases hi : i = a
    · subst i
      simp
    have hd : i.val ≠ a.val := fun e => hi (Fin.ext e)
    rw [ite_eq_right hi, add_zero]
    split_ifs <;> omega
  simp only [start, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_assoc]

theorem start_mono : Monotone P.start := by
  intro i j hij
  refine Nat.add_le_add le_rfl (sum_le_sum fun a _ => ?_)
  split_ifs <;> omega

theorem start_lt (j : ℕ) : P.start j < N := by
  refine lt_of_le_of_lt ?_ P.size
  rw [Fintype.sum_option]
  refine Nat.add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  split <;> omega

theorem block (a : Fin r) :
    P.len none ≤ P.start a.val ∧ P.start a.val ≤ P.last a ∧
      P.last a + 1 = P.start a.val + P.len (some a) ∧ P.last a + 1 < N := by
  have h := P.start_mono (Nat.zero_le a.val)
  rw [P.start_zero] at h
  have hl := P.pos (some a)
  have hn := P.start_lt (a.val + 1)
  unfold last
  rw [P.start_step] at hn ⊢
  omega

theorem disjoint {a c : Fin r} (h : a < c) : P.last a < P.start c.val := by
  have he := P.start_mono (show a.val + 1 ≤ c.val from h)
  unfold last
  have hp := P.pos none
  have hg := P.start_mono (Nat.zero_le c.val)
  rw [P.start_zero] at hg
  omega

theorem gap_injective : Function.Injective P.gap := by
  intro a c he
  have ha := P.block a
  have hc := P.block c
  unfold gap at he
  rcases lt_trichotomy a c with h | h | h
  · have := P.disjoint h
    omega
  · exact h
  · have := P.disjoint h
    omega

theorem gap_bounds (a : Fin r) : 1 ≤ P.gap a ∧ P.gap a + 1 < N := by
  have ha := P.block a
  have hp := P.pos none
  unfold gap
  omega

variable (W : Option (Fin r) → ℕ → Fin k → ℝ) (e : Fin k → ℝ)

def pack (j : ℕ) : Fin k → ℝ :=
  if j = N - 1 then e else if j < P.len none then W none j else
    ∑ a : Fin r, if P.start a.val ≤ j ∧ j ≤ P.last a then
      W (some a) (P.last a - j) else 0

theorem pack_extra : P.pack W e (N-1) = e := by simp [pack]

theorem pack_first {j : ℕ} (hj : j < P.len none) : P.pack W e j = W none j := by
  have h := P.start_lt 0
  rw [P.start_zero] at h
  rw [pack, ite_eq_right (by omega), ite_eq_left hj]

theorem pack_reverse (a : Fin r) {m : ℕ} (hm : m < P.len (some a)) :
    P.pack W e (P.last a-m) = W (some a) m := by
  have ha := P.block a
  rw [pack, ite_eq_right (by omega), ite_eq_right (by omega), sum_eq_single a]
  · rw [ite_eq_left (by omega), show P.last a - (P.last a-m) = m by omega]
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h | h
    · have := P.disjoint h
      exact ite_eq_right (by omega)
    · have := P.disjoint h
      exact ite_eq_right (by omega)
  · simp

end Layout

end RankCompetition.TR05.Jet.Terminal.Weight
