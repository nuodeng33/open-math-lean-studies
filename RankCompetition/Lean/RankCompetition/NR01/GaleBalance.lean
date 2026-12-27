module

public import RankCompetition.NR01.GaleGeometry
public import RankCompetition.NR01.GaleClassify
public import RankCompetition.NR01.GalePackA
public import RankCompetition.NR01.GalePackB
public import RankCompetition.NR01.GalePackC
public import RankCompetition.NR01.GalePackD
public import RankCompetition.NR01.GalePackE
public import RankCompetition.NR01.GalePackF

/-!
For polygons of size at least 25, a width-nine factorization forces both affine slices to have dimension five.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

theorem impossible : ¬ Evidence := by
  intro h
  obtain ⟨i,hi,ho⟩ := classify h
  interval_cases i
  · exact noRun00 ho
  · exact noRun01 ho
  · exact noRun02 ho
  · exact noRun03 ho
  · exact noRun04 ho
  · exact noRun05 ho
  · exact noRun06 ho
  · exact noRun07 ho
  · exact noRun08 ho
  · exact noRun09 ho
  · exact noRun10 ho
  · exact noRun11 ho
  · exact noRun12 ho
  · exact noRun13 ho
  · exact noRun14 ho
  · exact noRun15 ho
  · exact noRun16 ho
  · exact noRun17 ho
  · exact noRun18 ho
  · exact noRun19 ho
  · exact noRun20 ho
  · exact noRun21 ho
  · exact noRun22 ho
  · exact noRun23 ho
  · exact noRun24 ho
  · exact noRun25 ho
  · exact noRun26 ho
  · exact noRun27 ho
  · exact noRun28 ho
  · exact noRun29 ho
  · exact noRun30 ho
  · exact noRun31 ho

variable {n : ℕ} [NeZero n]

theorem dimension_bound (p : Odd.Pair n 9) (hn : 25 ≤ n) : 5 ≤ finrank ℝ p.dir :=
  Nat.le_of_not_gt fun h => impossible (of_four p hn (by omega))

theorem balanced (p : Odd.Pair n 9) (hn : 25 ≤ n) :
    finrank ℝ p.dir = 5 ∧ finrank ℝ p.flip.dir = 5 := by
  have ha := dimension_bound p hn
  have hb := dimension_bound p.flip hn
  have he := p.dimension_sum (by omega)
  omega

theorem real_factors (hn : 25 ≤ n) (h : Factors (slack n) 9) :
    ∃ p : Odd.Pair n 9, finrank ℝ p.dir = 5 ∧ finrank ℝ p.flip.dir = 5 ∧
      finrank ℝ p.space = 6 ∧ finrank ℝ p.flip.space = 6 := by
  obtain ⟨p⟩ := Odd.Pair.of_factors (by omega) h
  obtain ⟨ha,hb⟩ := balanced p hn
  refine ⟨p,ha,hb,?_⟩
  rw [← p.mass_dim (by omega),← p.flip.mass_dim (by omega),ha,hb]
  exact ⟨rfl,rfl⟩

end RankCompetition.NR01.Gale
