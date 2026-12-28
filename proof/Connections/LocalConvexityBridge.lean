module
public import LocalConvexity
public import Connections.DegreeTwenty
public import Connections.FiniteWindows
public import MatrixCertificates.ClosureModels

@[expose] public section

/-! Concrete instantiation of TYPICAL-COST.md §§1–3. We use the relative
topology on the nonzero-leading-coefficient locus throughout. -/

set_option autoImplicit false

namespace MF25.LocalConvexity.Circuits
open MultiplicationBudget MultiplicationBudget.AlgebraicBoundary

/-- The target space in degree r, with its subspace topology. -/
abbrev Targets (r : ℕ) := {v : Fin (r+1) → ℝ // v (Fin.last r) ≠ 0}

/-- Real programs at budget m, with no restriction on intermediate degrees. -/
def E (m r : ℕ) : Set (Targets r) :=
  {v | v.val ∈ RationalChart.outputs m r}

/-- The complement of the relative closure in the exact-degree locus. -/
def H (m r : ℕ) : Set (Targets r) := (closure (E m r))ᶜ

def Gap (m r : ℕ) : Prop := (H m r).Nonempty

theorem image_E (m r : ℕ) : Subtype.val '' E m r = exactOutputs m r := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, hu⟩
  · rintro ⟨hl,hp⟩
    exact ⟨⟨v,hl⟩,hp,rfl⟩

theorem mem_relative_closure (m r : ℕ) (v : Targets r) :
    v ∈ closure (E m r) ↔ v.val ∈ closure (exactOutputs m r) := by
  rw [closure_subtype, image_E]

theorem no_gap_iff (m r : ℕ) : ¬ Gap m r ↔ DenseAt m r := by
  constructor
  · intro h v hv
    apply (mem_relative_closure m r ⟨v,hv⟩).mp
    by_contra missing
    exact h ⟨⟨v,hv⟩, missing⟩
  · rintro dense ⟨v,out⟩
    exact out ((mem_relative_closure m r v).mpr (dense v v.property))

theorem gap_iff (m r : ℕ) : Gap m r ↔ ¬ DenseAt m r :=
  not_not.symm.trans (not_congr (no_gap_iff m r))

theorem maximum (m : ℕ) : MaximumAt Gap d m :=
  ⟨(no_gap_iff m _).mpr (d_greatest m).1,
    fun r h => (d_greatest m).2 ((no_gap_iff m r).mp h)⟩

theorem covered20 : ¬ Gap 5 20 :=
  (no_gap_iff 5 _).mpr OneHole.covered_twenty

theorem covered30 : ¬ Gap 6 30 :=
  (no_gap_iff 6 _).mpr ((dense_six_iff _).mpr six_dense_at_thirty)

theorem missing31 : Gap 6 31 :=
  (gap_iff 6 _).mpr fun h => not_six_dense_at_thirty_one ((dense_six_iff _).mp h)

theorem upper5 (r : ℕ) (hr : 20 < r) : Gap 5 r :=
  (gap_iff 5 r).mpr fun h => (not_le_of_gt hr)
    (((d_greatest 5).2 h).trans FiveUpper.real_le_twenty)

theorem upper6 (r : ℕ) (hr : 32 < r) : Gap 6 r :=
  (gap_iff 6 r).mpr fun h => (not_le_of_gt hr) (six_dense_degree_le ((dense_six_iff _).mp h))

theorem degree_six : d 6 = 32 - 2 * bit (Gap 6 32) := by
  apply two_candidates (hi := 32) (maximum 6) covered30 upper6
  intro r a b
  have : r = 31 := by omega
  exact this.symm ▸ missing31

theorem degree_six_gap : gap 6 = 2 * bit (Gap 6 32) := by
  rw [gap, D_six, degree_six]
  rcases bit_spec (Gap 6 32) with h | h <;> omega

/-- The open gap is the relative interior of *exact* cost seven. -/
theorem gap_region_six :
    H 6 32 = interior {v : Targets 32 | v.val ∈ Degree32Cost.sevenTargets} := by
  rw [H, ← interior_compl]
  congr 1
  ext v
  change v.val ∉ Upper.coefficientOutputs 32 ↔ v.val ∈ Degree32Cost.sevenTargets
  rw [Degree32Cost.seven_iff, and_iff_right v.property]

theorem gap_six_iff_cost_cube :
    Gap 6 32 ↔ ∃ (v : Fin 33 → ℚ) (r : ℚ), 0 < r ∧
      ∀ w : Fin 33 → ℝ, (∀ i, |(v i : ℝ) - w i| ≤ (r : ℝ)) → w ∈ Degree32Cost.sevenTargets := by
  rw [← Degree32Cost.gap_six_eq_two_iff_closed_rational_cube, degree_six_gap]
  by_cases h : Gap 6 32 <;> simp [bit, h]

theorem upper7_of_window (window : ∀ r, 44 < r → r ≤ 46 → Gap 7 r) :
    ∀ r, 44 < r → Gap 7 r := by
  intro r above
  by_cases h : r ≤ 46
  · exact window r above h
  apply (gap_iff _ _).mpr
  intro dense
  exact h (((d_greatest 7).2 dense).trans ((d_le_D 7).trans FiveUpper.seven_algebraic_le))

theorem upper8_of_window (window : ∀ r, 56 < r → r ≤ 61 → Gap 8 r) :
    ∀ r, 56 < r → Gap 8 r := by
  intro r above
  by_cases h : r ≤ 61
  · exact window r above h
  apply (gap_iff _ _).mpr
  intro dense
  exact h (((d_greatest 8).2 dense).trans ((d_le_D 8).trans FiveUpper.eight_algebraic_le))

/-- Only concrete geometric input for budget seven. -/
structure Seven : Prop where
  covered42 : DenseAt 7 42
  missing43 : Gap 7 43
  window7 : ∀ r, 44 < r → r ≤ 46 → Gap 7 r

/-- Only concrete geometric input for budget eight. -/
structure Eight : Prop where
  covered55 : DenseAt 8 55
  window8 : ∀ r, 56 < r → r ≤ 61 → Gap 8 r

def Remaining : Prop := Seven ∧ Eight

theorem inputs_iff : Inputs Gap d ↔ Remaining := by
  constructor
  · intro h
    exact ⟨⟨(no_gap_iff _ _).mp h.covered42, h.missing43,
      fun r hr _ => h.upper 7 (by decide) (by decide) r hr⟩,
      ⟨(no_gap_iff _ _).mp h.covered55, fun r hr _ => h.upper 8 (by decide) (by decide) r hr⟩⟩
  · rintro ⟨s,e⟩
    refine ⟨fun m _ _ => maximum m, covered20, covered30,
      (no_gap_iff _ _).mpr s.covered42, (no_gap_iff _ _).mpr e.covered55,
      missing31, s.missing43, ?_⟩
    intro m low high
    interval_cases m
    · exact upper5
    · exact upper6
    · exact upper7_of_window s.window7
    · exact upper8_of_window e.window8

theorem degree_seven (h : Seven) : d 7 = 44 - 2 * bit (Gap 7 44) := by
  apply two_candidates (hi := 44) (maximum 7) ((no_gap_iff _ _).mpr h.covered42)
    (upper7_of_window h.window7)
  intro r a b
  exact (show r = 43 by omega).symm ▸ h.missing43

theorem degree_eight (h : Eight) : d 8 = 56 - bit (Gap 8 56) := by
  simpa using two_candidates (hi := 56) (maximum 8) ((no_gap_iff _ _).mpr h.covered55)
    (upper8_of_window h.window8) (by intros; omega)

/-- The first equivalence needs no hypotheses at budget eight. -/
theorem first_of_seven (h : Seven) :
    (2 * d 6 ≤ d 5 + d 7 ↔ 2 * bit (Gap 6 32) ≥ bit (Gap 7 44)) ∧
    (2 * d 6 ≤ d 5 + d 7 ↔ (Gap 7 44 → Gap 6 32)) := by
  by_cases a : Gap 6 32 <;> by_cases b : Gap 7 44 <;>
    simp [OneHole.d_five, degree_six, degree_seven h, bit, a, b]

theorem degrees_of_remaining (h : Remaining) :
    d 5 = 20 ∧ d 6 = 32 - 2 * bit (Gap 6 32) ∧
    d 7 = 44 - 2 * bit (Gap 7 44) ∧ d 8 = 56 - bit (Gap 8 56) :=
  degrees (inputs_iff.mpr h)

theorem first_of_remaining (h : Remaining) :
    (2 * d 6 ≤ d 5 + d 7 ↔ 2 * bit (Gap 6 32) ≥ bit (Gap 7 44)) ∧
    (2 * d 6 ≤ d 5 + d 7 ↔ (Gap 7 44 → Gap 6 32)) :=
  first_iff (inputs_iff.mpr h)

theorem second_of_remaining (h : Remaining) :
    (2 * d 7 ≤ d 6 + d 8 ↔ 4 * bit (Gap 7 44) ≥ 2 * bit (Gap 6 32) + bit (Gap 8 56)) ∧
    (2 * d 7 ≤ d 6 + d 8 ↔ (Gap 6 32 ∨ Gap 8 56 → Gap 7 44)) :=
  second_iff (inputs_iff.mpr h)

theorem simultaneous_of_remaining (h : Remaining) :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    bit (Gap 6 32) = bit (Gap 7 44) ∧ bit (Gap 7 44) ≥ bit (Gap 8 56) :=
  simultaneous_iff (inputs_iff.mpr h)

theorem triples_of_remaining (h : Remaining) :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    (d 6, d 7, d 8) = (32, 44, 56) ∨ (d 6, d 7, d 8) = (30, 42, 56) ∨
      (d 6, d 7, d 8) = (30, 42, 55) :=
  triples_iff (inputs_iff.mpr h)

end MF25.LocalConvexity.Circuits
