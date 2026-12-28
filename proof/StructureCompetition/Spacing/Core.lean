module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Finite menus and two endpoint flags for SPACING

The sequence index, the capacity k and the number of grid intervals
are independent. A wall coinciding with a menu position contributes
a zero-length edge, with the endpoint flag still set.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

/-- First and last interval flags, in that order. Both hold for the empty menu. -/
abbrev Role := Bool × Bool

def role (r i : ℕ) : Role := (decide (i = 0), decide (i = r))

/-- Positions 1 through r are the menu. Entries outside 0 through r+1
are immaterial. Only the two end intervals may have length zero. -/
structure Menu where
  r : ℕ
  node : ℕ → ℝ
  left : node 0 = 0
  right : node (r+1) = 1
  ordered : ∀ i, i ≤ r → node i ≤ node (i+1)
  strict : ∀ i, 0 < i → i < r → node i < node (i+1)

namespace Menu

variable (m : Menu)

lemma mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ m.r+1) : m.node i ≤ m.node j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (m.ordered j (by omega))

lemma node_mem {i : ℕ} (hi : i ≤ m.r+1) : m.node i ∈ Icc (0:ℝ) 1 :=
  ⟨m.left ▸ m.mono (Nat.zero_le i) hi, m.right ▸ m.mono hi le_rfl⟩

lemma strict_between {i j : ℕ} (hi : 0 < i) (h : i < j) (hj : j ≤ m.r) :
    m.node i < m.node j :=
  (m.strict i hi (by omega)).trans_le (m.mono h (by omega))

noncomputable def countLE (x : ℝ) : ℕ :=
  (Finset.range m.r |>.filter fun i => m.node (i+1) ≤ x).card

/-- Empirical CDF with a non-strict test at each atom. -/
noncomputable def empirical (x : ℝ) := (m.countLE x : ℝ) / m.r

lemma countLE_le (x : ℝ) : m.countLE x ≤ m.r :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- Locate the CDF value between adjacent nodes, including atoms at 0 and 1. -/
theorem countLE_bracket {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    m.node (m.countLE x) ≤ x ∧ x ≤ m.node (m.countLE x + 1) := by
  let S := (Finset.range (m.r+1)).filter fun i => m.node i ≤ x
  have hs : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [m.left]; exact hx.1⟩⟩
  let j := S.max' hs
  obtain ⟨hj, hl⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  have hj' : j ≤ m.r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hle {i : ℕ} (hi : i ≤ m.r) (h : m.node i ≤ x) : i ≤ j :=
    Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  have he : m.countLE x = j := by
    unfold countLE
    rw [show ((Finset.range m.r).filter fun i => m.node (i+1) ≤ x) = Finset.range j from ?_,
      Finset.card_range]
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => hle h.1 h.2, fun h => ⟨h.trans_le hj',
      (m.mono h (by omega)).trans hl⟩⟩
  rw [he]
  refine ⟨hl, ?_⟩
  rcases hj'.eq_or_lt with h|h
  · rw [h, m.right]
    exact hx.2
  · by_contra! ht
    exact (Nat.not_succ_le_self j) (hle h ht.le)

end Menu

/-- Setting minCount to 1 gives nonempty menus. Setting it to 0 allows
the empty menu, and setting it to k enforces the exact budget. -/
structure Problem where
  k : ℕ → ℕ
  grid : ℕ → Finset ℝ
  cost : ℕ → Role → ℝ → ℝ → ℝ
  minCount : ℕ → ℕ := fun _ => 1

namespace Problem

variable (P : Problem) (N : ℕ) (m : Menu)

def Valid : Prop :=
  P.minCount N ≤ m.r ∧ m.r ≤ P.k N ∧ ∀ i ≤ m.r+1, m.node i ∈ P.grid N

noncomputable def edgeCost (i : ℕ) : ℝ :=
  P.cost N (role m.r i) (m.node i) (m.node (i+1))

noncomputable def value : ℝ :=
  (Finset.range (m.r+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m.r)⟩ (P.edgeCost N m)

lemma value_le_iff (c : ℝ) :
    P.value N m ≤ c ↔ ∀ i ≤ m.r, P.edgeCost N m i ≤ c := by
  have hne : (Finset.range (m.r+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have h := Finset.sup'_le_iff hne (P.edgeCost N m) (a := c)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at h
  exact h

lemma edgeCost_le {i : ℕ} (hi : i ≤ m.r) : P.edgeCost N m i ≤ P.value N m :=
  (P.value_le_iff N m _).mp le_rfl i hi

/-- Only edges of actual admissible menus require a local cost law.
Endpoint flags may follow different laws before taking the limit. -/
def Edge (s : Role) (x y : ℝ) : Prop :=
  ∃ M : Menu, P.Valid N M ∧ ∃ i ≤ M.r,
    role M.r i = s ∧ M.node i = x ∧ M.node (i+1) = y

lemma edge_of_valid (h : P.Valid N m) {i : ℕ} (hi : i ≤ m.r) :
    P.Edge N (role m.r i) (m.node i) (m.node (i+1)) := ⟨m, h, i, hi, rfl, rfl, rfl⟩

lemma edge_bounds {s : Role} {x y : ℝ} (h : P.Edge N s x y) :
    0 ≤ x ∧ x ≤ y ∧ y ≤ 1 := by
  obtain ⟨M, _, i, hi, rfl, rfl, rfl⟩ := h
  exact ⟨(M.node_mem (by omega : i ≤ M.r+1)).1, M.ordered i hi,
    (M.node_mem (by omega : i+1 ≤ M.r+1)).2⟩

def values : Set ℝ := {v | ∃ M, P.Valid N M ∧ P.value N M = v}

noncomputable def optimum : ℝ := sInf (P.values N)

lemma values_finite : (P.values N).Finite := by
  let S : Set (Role × ℝ × ℝ) := univ ×ˢ (↑(P.grid N) ×ˢ (↑(P.grid N) : Set ℝ))
  have hs : S.Finite := finite_univ.prod ((P.grid N).finite_toSet.prod (P.grid N).finite_toSet)
  refine (hs.image (fun w => P.cost N w.1 w.2.1 w.2.2)).subset ?_
  rintro _ ⟨M, hm, rfl⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.range (M.r+1)).Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
    (P.edgeCost N M)
  have hi' := Finset.mem_range.mp hi
  exact ⟨(role M.r i, M.node i, M.node (i+1)), ⟨Set.mem_univ _, hm.2.2 _ (by omega),
    hm.2.2 _ (by omega)⟩, he.symm⟩

lemma optimum_le (hm : P.Valid N m) : P.optimum N ≤ P.value N m :=
  csInf_le (P.values_finite N).bddBelow ⟨m, hm, rfl⟩

theorem exists_optimal (hne : ∃ M, P.Valid N M) :
    ∃ M, P.Valid N M ∧ P.value N M = P.optimum N := by
  obtain ⟨M, hm⟩ := hne
  exact (P.values_finite N).isCompact.sInf_mem ⟨_, M, hm, rfl⟩

end Problem

/-- Finite grids with both walls and a uniform o(1/k) rounding error.
The capacity may grow along an arbitrary sequence of problem sizes. -/
structure Fine (P : Problem) : Prop where
  grow : Tendsto P.k atTop atTop
  budget : ∀ᶠ N in atTop, P.minCount N ≤ P.k N
  walls : ∀ᶠ N in atTop, 0 ∈ P.grid N ∧ 1 ∈ P.grid N
  mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x ∈ Icc (0:ℝ) 1,
    ∃ y ∈ P.grid N, y ∈ Icc (0:ℝ) 1 ∧ (P.k N : ℝ) * |y-x| ≤ ε

/-- Uniform form of bounded scaled gaps at every fixed upper cost level. -/
def Confined (P : Problem) : Prop :=
  ∀ c : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ m : Menu, P.Valid N m →
    P.value N m ≤ c → ∀ i ≤ m.r, (P.k N : ℝ) * (m.node (i+1) - m.node i) ≤ B

/-- Exact epsilon formulation of the two local implications. For zero
length the mass bound is automatic and the upper construction never
uses a zero-length edge, so the laws need only concern x<y. -/
def ThresholdLaw (P : Problem) (c : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    ∀ s x y, P.Edge N s x y → x < y → (P.k N : ℝ) * (y-x) ≤ B →
    ∀ z ∈ Icc x y,
      (P.cost N s x y ≤ c → (P.k N : ℝ) * (y-x) ≤ G z + ε) ∧
      ((P.k N : ℝ) * (y-x) ≤ G z - ε → P.cost N s x y ≤ c)

end StructureCompetition.Spacing
