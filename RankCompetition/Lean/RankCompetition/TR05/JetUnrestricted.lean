import RankCompetition.TR05.JetHomogeneous
import RankCompetition.TR05.JetCriterion

/-!
A finite linear algebra test in the original homogeneous factors. All coordinates in
every mode are free, and individual paths may have vanishing constant term.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ} {I : Type} [Fintype I] {b : I → ℕ}

/-- One coefficient space per block, with tensor entries indexed by their native digits. -/
theorem of_columns (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hb : ∀ j, 0 < b j) (hs : ∑ j, b j = r) (hl : Fintype.card I < r)
    (f : Arrays b (Digit n univ))
    (h : r * (∑ i, (n i - 1)) + Fintype.card I ≤
      finrank ℝ (columns (raw n univ) hb f)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  exact of_partition p hd hn hr hg b hb hs hl (lifted p hb f h)

/-- A rank witness may equivalently be supplied by independent linear combinations
of columns. This form allows taking limits after rescaling or changing bases. -/
theorem of_combinations (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hb : ∀ j, 0 < b j) (hs : ∑ j, b j = r) (hl : Fintype.card I < r)
    (f : Arrays b (Digit n univ))
    {J : Type} [Fintype J] (w : J → Cell n univ → ℝ)
    (hc : r * (∑ i, (n i - 1)) + Fintype.card I ≤ Fintype.card J)
    (hw : ∀ j, w j ∈ columns (raw n univ) hb f)
    (hi : LinearIndependent ℝ w) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  let v : J → columns (raw n univ) hb f := fun j => ⟨w j,hw j⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (columns (raw n univ) hb f).subtype hi
  exact of_columns hd hn hr hg hb hs hl f (hc.trans hv.fintype_card_le_finrank)

end RankCompetition.TR05.Jet
