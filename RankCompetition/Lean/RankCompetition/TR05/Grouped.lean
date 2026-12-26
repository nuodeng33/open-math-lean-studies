import RankCompetition.TR05.GroupCapacity
import RankCompetition.TR05.GroupOrdinary
import RankCompetition.TR05.Witness

/-!
A mode grouping theorem for TR-05. The column-space count in a
single large mode is a consequence of the stated generic hypothesis.
No identifiability of the grouped or reduced format is assumed.
-/

set_option autoImplicit false
noncomputable section
open NLA.Statements.TR06 Finset
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

/-- Necessary bound on rank after removing a single coefficient mode. -/
theorem complementary_bound (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (j : Fin d) :
    r + (∑ i ∈ ({j} : Finset (Fin d))ᶜ, (n i - 1)) ≤
      ∏ i ∈ ({j} : Finset (Fin d))ᶜ, n i := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨w,hm,h⟩ := Pair.Block.ordinary_point p (by omega)
    (fun i => by have := hn i;omega) hr hg
  exact Pair.Block.room_at j w hr hm h

/-- A sufficient test expressed only in the original mode sizes. -/
theorem grouped (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (S : Finset (Fin d))
    (hs : S.Nonempty) (ht : 2 ≤ (Sᶜ).card)
    (hu : r ≤ ∏ i ∈ S, n i)
    (hv : r + (∑ i ∈ Sᶜ, (n i - 1)) ≤ ∏ i ∈ Sᶜ, n i) :
    InfiniteMean n r := by
  obtain ⟨p,a,b,x,hab,hx,hw⟩ := Pair.Block.exists_test S hn hr hs ht hu hv
  exact Pair.infinite_of_test hd hn hr hg hab hx hw

/-- Every identifiable rank up to the largest mode size. -/
theorem one_large (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (j : Fin d) (hj : r ≤ n j) :
    InfiniteMean n r :=
  grouped hd hn hr hg {j} (singleton_nonempty _)
    (by rw [card_compl,Fintype.card_fin,card_singleton]; omega)
    (by simpa using hj) (complementary_bound hd hn hr hg j)

theorem one_large_dichotomy (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (j : Fin d) (hj : r ≤ n j) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  ⟨one_large hd hn hr hg j hj,Pair.angular hd hn hr hg⟩

/-- In particular the rank-two-mode family is settled at every
admissible rank, including all rectangular pencils. -/
theorem pencil (n : Fin 3 → ℕ) (hn : ∀ i, 2 ≤ n i) (h0 : n 0 = 2)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have h := complementary_bound le_rfl hn hr hg 2
  rw [show ({2} : Finset (Fin 3))ᶜ = {0,1} by decide] at h
  simp [h0] at h
  exact one_large_dichotomy le_rfl hn hr hg 1 (by have := hn 1; omega)

end RankCompetition.TR05
