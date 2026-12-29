import RankCompetition.TR05.JetCircuitWitness
import RankCompetition.TR05.JetCircuitEqual
import RankCompetition.TR05.JetCircuitSix
import RankCompetition.TR05.JetSquares

/-!
All equal sizes, every order, at all admissible ranks in the question.
The result for triples uses a free homogeneous perturbation and an
optional extra singleton. Neither construction assumes identifiability
at the numerical upper bound, even for the largest integer rank.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Circuit Plane

variable {d r m a : ℕ} {n : Fin d → ℕ}

/-- Any valid allocation on the three original axes suffices. -/
theorem of_schedule (hd : d = 3) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (T : Three (univ : Finset (Fin d))) (hab : n T.x ≤ n T.y)
    (hm : r ≤ m) (hs : Scheduled (n T.x) (n T.y) (n T.z) m) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨I,U,L,hc,H⟩ := hs
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨f,hf⟩ := schedule_witness T p (hn T.x) hab e H
  refine below (by omega) hn hr hg H.width_pos (hm.trans_eq H.width_add.symm) ?_ f ?_
  · rw [H.width_add,Layout.label_count]
    exact H.fewer
  rwa [H.width_add]

theorem equal_triple {n : Fin 3 → ℕ} (hn : ∀ i, 2 ≤ n i) (he : ∀ i, n i = a)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases h : a ≤ 4
  · exact four_all (by decide) hn hr hg (fun i => by rw [he];exact h)
  have ht : r ≤ a^3/(3*a-2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 3*a-2)).mpr
    rw [show 3*a-2=1+3*(a-1) by omega]
    simpa [he] using ambient (by decide) hn hr hg
  by_cases h₆ : a = 6
  · subst a
    refine ⟨certified (by decide) hn hr hg Radix.Mod6_6_6_13.rank (Function.Embedding.refl _)
      ?_ ht,Pair.angular (by decide) hn hr hg⟩
    intro i
    rw [he]
    fin_cases i <;> decide
  obtain ⟨T⟩ := choose_three (show (univ : Finset (Fin 3)).card = 3 by simp)
  apply of_schedule rfl hn hr hg T (by rw [he,he]) ht
  rw [he,he,he]
  exact scheduled_equal (by omega) h₆

/-- No further restriction on equal-size identifiable formats. -/
theorem all_equal (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (he : ∀ i, n i = a)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hd.eq_or_lt with h|h
  · subst d;exact equal_triple hn he hr hg
  exact equal_sides h hn he hr hg

end RankCompetition.TR05.Jet
