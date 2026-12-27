module

public import LogRank.RealMenuDet
public import LogRank.StripLibrary
import Mathlib.Data.Fintype.Powerset

/-! Each strategy is a real linear span of actual rows. Restricting
the generator list by rank fixes the set of available strategies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.RealMenu

open StructureCompetition

variable {X Y : Type} {f : X → Y → Bool} {S : Finset X} {q : ℕ}

/-- Use the real row vectors in the ambient sup norm. -/
def rowSpace (f : X → Y → Bool) (S : Finset X) : Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ (Set.range (bitMatrix (strip f S)).row)

theorem row_mem (f : X → Y → Bool) {x : X} (hx : x ∈ S) :
    (bitMatrix f).row x ∈ rowSpace f S :=
  Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩

theorem rowSpace_dim [Fintype Y] (f : X → Y → Bool) (S : Finset X) :
    Module.finrank ℝ (rowSpace f S) = (bitMatrix (strip f S)).rank :=
  Matrix.finrank_span_range_row _

def radius (q : ℕ) : ℝ := 1 / ((q+1).factorial : ℝ)

theorem radius_pos (q : ℕ) : 0 < radius q :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem radius_anti {p q : ℕ} (h : p ≤ q) : radius q ≤ radius p :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.succ_le_succ h)))

theorem binary (f : X → Y → Bool) (x : X) (y : Y) :
    (bitMatrix f).row x y = 0 ∨ (bitMatrix f).row x y = 1 := by
  cases h : f x y <;> simp [Matrix.row_apply,h]

theorem row_distance [Fintype Y] (h : Thin f q S) {x : X}
    (hx : (bitMatrix f).row x ∉ rowSpace f S) {z : Y → ℝ} (hz : z ∈ rowSpace f S) :
    radius q ≤ dist ((bitMatrix f).row x) z := by
  let M := bitMatrix (strip f S)
  obtain ⟨c,hc,he⟩ := code_columns M.transpose
  let B := M.transpose.col ∘ c
  have hs : Submodule.span ℝ (Set.range B) = rowSpace f S := he
  rw [← hs] at hx hz
  have hdim : M.transpose.rank ≤ q := (Matrix.rank_transpose M).trans_le h
  apply (radius_anti hdim).trans
  exact separation B hc (fun i y => binary f (c i).val y) _ (binary f x) hx hz

/-- Each label records a subset of actual rows of rank at most q. -/
abbrev Index (f : X → Y → Bool) (q : ℕ) := {S : Finset X // Thin f q S}

instance index_nonempty (f : X → Y → Bool) (q : ℕ) : Nonempty (Index f q) :=
  ⟨⟨∅,thin_empty _ _⟩⟩

def strategy (f : X → Y → Bool) (q : ℕ) (i : Index f q) : Set (Y → ℝ) :=
  rowSpace f i.val

open scoped Classical in
/-- On a nonempty row domain the targets are precisely the actual
Boolean rows. On an empty domain use the singleton zero target. -/
def targets (f : X → Y → Bool) : Set (Y → ℝ) :=
  if Nonempty X then Set.range (bitMatrix f).row else {0}

theorem targets_eq [Nonempty X] (f : X → Y → Bool) :
    targets f = Set.range (bitMatrix f).row := by
  unfold targets
  rw [ite_eq_left ‹Nonempty X›]

theorem row_target (f : X → Y → Bool) (x : X) : (bitMatrix f).row x ∈ targets f := by
  let _ : Nonempty X := ⟨x⟩
  rw [targets_eq]
  exact Set.mem_range_self _

theorem targets_cases {v : Y → ℝ} (hv : v ∈ targets f) :
    v = 0 ∨ ∃ x, (bitMatrix f).row x = v := by
  unfold targets at hv
  split at hv
  · exact Or.inr hv
  exact Or.inl hv

theorem targets_nonempty (f : X → Y → Bool) : (targets f).Nonempty := by
  unfold targets
  split
  · next h => exact Set.range_nonempty _
  exact Set.singleton_nonempty _

theorem targets_compact [Finite X] [Fintype Y] (f : X → Y → Bool) : IsCompact (targets f) := by
  unfold targets
  split
  · exact (Set.finite_range _).isCompact
  exact isCompact_singleton

theorem strategy_nonempty (f : X → Y → Bool) (q : ℕ) (i : Index f q) :
    (strategy f q i).Nonempty := ⟨0,Submodule.zero_mem _⟩

theorem strategy_closed [Fintype Y] (f : X → Y → Bool) (q : ℕ) (i : Index f q) :
    IsClosed (strategy f q i) := (rowSpace f i.val).isClosed_of_finiteDimensional

theorem missed_row [Fintype Y] (i : Index f q) {x : X}
    (hx : (bitMatrix f).row x ∉ strategy f q i) :
    radius q ≤ strategyErr (strategy f q) i ((bitMatrix f).row x) := by
  rw [strategyErr_eq_infDist_S,Metric.le_infDist (strategy_nonempty f q i)]
  exact fun _ hz => row_distance i.property hx hz

theorem hit [Fintype Y] (i : Index f q) {v : Y → ℝ} (hv : v ∈ strategy f q i) :
    strategyErr (strategy f q) i v = 0 := by
  rw [strategyErr_eq_infDist_S]
  exact Metric.infDist_zero_of_mem hv

theorem hit_iff [Fintype Y] (i : Index f q) (x : X) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < radius q) :
    strategyErr (strategy f q) i ((bitMatrix f).row x) ≤ t ↔
      (bitMatrix f).row x ∈ strategy f q i := by
  exact ⟨fun h => Classical.byContradiction fun hn => ht'.not_ge ((missed_row i hn).trans h),
    fun h => (hit i h).trans_le ht⟩

open scoped Classical in
/-- Saturate a label by including every actual row in its span. -/
def saturate [Fintype X] (i : Index f q) : Finset X :=
  Finset.univ.filter fun x => (bitMatrix f).row x ∈ strategy f q i

open scoped Classical in
theorem mem_saturate [Fintype X] (i : Index f q) (x : X) :
    x ∈ saturate i ↔ (bitMatrix f).row x ∈ strategy f q i :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem saturate_space [Fintype X] (i : Index f q) :
    rowSpace f (saturate i) = rowSpace f i.val := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨x,rfl⟩
    exact (mem_saturate i x.val).mp x.property
  rintro _ ⟨x,rfl⟩
  exact row_mem f ((mem_saturate i x.val).mpr (row_mem f x.property))

theorem saturate_thin [Fintype X] [Fintype Y] (i : Index f q) : Thin f q (saturate i) := by
  rw [Thin,← rowSpace_dim,saturate_space,rowSpace_dim]
  exact i.property

end LogRank.RealMenu
