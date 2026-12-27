module

public import RankCompetition.NR01.SharedOne
public import RankCompetition.NR01.SharedIntrinsic
public import RankCompetition.NR01.Eleven

/-!
For each positive j the predicted rank is equivalent to an obstruction for
j arbitrary connected sets of matrix pairs. It supplies a uniform intrinsic gap
through the stable core. At sizes 41 through 48 the conclusion is unconditional.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

/-- With a fixed number of available strategies, even arbitrary connected
sets of parameters cannot jointly approximate all test orders. This test
is stronger than just ruling out a menu of stable components. -/
def Separated (n j r : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ S : Fin j → Set (source n j r), (∀ u, IsConnected (S u)) →
    ∃ x ∈ tests (slack n) j, ∀ u, ∀ p ∈ S u, ε ≤ dist x (emit n j r p)

theorem connected_iff (hn : 3 ≤ n) (hj : 1 ≤ j) : Separated n j (prediction n-1) ↔
    Exact n (prediction n) := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨upper n hn,?_⟩
    intro s hs
    by_contra! hl
    obtain ⟨S,hS,hx⟩ := one_connected hn
      (Factors.pad hs (show s ≤ prediction n-1 by omega)) j
    obtain ⟨x,hK,he⟩ := h (fun _ => S) (fun _ => hS)
    obtain ⟨p,hp,rfl⟩ := hx hK
    exact hδ.not_ge (by simpa only [dist_self] using he ⟨0,hj⟩ p hp)
  intro he
  exact ⟨buffer n,(buffer_positive hn).mpr he,fun S hS => isolate hn le_rfl S hS⟩

theorem original_iff :
    Target ↔ ∀ n : ℕ, 3 ≤ n → ∀ j : ℕ, 1 ≤ j → Separated n j (prediction n-1) := by
  constructor
  · exact fun h n hn _ hj => (connected_iff hn hj).mpr (h n hn)
  exact fun h n hn => (connected_iff hn le_rfl).mp (h n hn _ le_rfl)

/-- The fixed-count obstruction implies the quantitative intrinsic advantage
for all menu sizes at once, on their respective test spaces. -/
theorem uniform_of_separated (hn : 3 ≤ n) (hj : 1 ≤ j)
    (h : Separated n j (prediction n-1)) : Uniform n (prediction n-1) :=
  uniform_of_exact hn le_rfl (cover_predecessor hn le_rfl) ((connected_iff hn hj).mp h)

theorem uniform_two_less (hn : 4 ≤ n) (h : Exact n (prediction n)) :
    Uniform n (prediction n-2) :=
  uniform_of_exact (by omega) (by omega) (cover_two_less hn le_rfl) h

theorem eleven_gap (hl : 41 ≤ n) (hu : n ≤ 48) :
    Uniform n 9 ∧ Uniform n 10 ∧ ∀ j : ℕ, 1 ≤ j → Separated n j 10 := by
  have he := eleven_prediction hl hu
  have h : ∀ j : ℕ, 1 ≤ j → Separated n j (prediction n-1) :=
    fun _ hj => (connected_iff (by omega) hj).mpr he
  have ht := uniform_two_less (by omega) he
  have hs := uniform_of_separated (by omega) le_rfl (h _ le_rfl)
  rw [show prediction n = 11 by interval_cases n <;> decide] at h ht hs
  exact ⟨ht,hs,h⟩

end RankCompetition.NR01.Shared
