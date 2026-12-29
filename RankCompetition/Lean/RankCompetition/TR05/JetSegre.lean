import RankCompetition.TR05.ActualTangents
import RankCompetition.TR05.ColumnOpen
import RankCompetition.TR05.JetReindex

/-!
A necessary dimension bound for any fixed space capturing all the analytic
splits of a general Segre jet. The block sizes form an arbitrary partition
of the original rank. The hypothesis is complex identifiability in the
original dimensions.
-/

set_option autoImplicit false
noncomputable section
open Module Finset Filter NLA.Statements.TR06 NLA.TR06.Segre
open scoped Topology Classical
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ} {I : Type} [Fintype I] {b : I → ℕ}

theorem segre_contact (p : Entry n) (hd : 0 < d) (hn : ∀ i, 0 < n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (hb : ∑ i, b i = r)
    {α : Table b ℝ} (h : ∀ i, Function.Injective (α i)) :
    General (fun x : Table b (Pt (Coord p univ)) =>
      ∀ (F : I → ℝ × ℝ → Pt (Coord p univ)) (M : Submodule ℝ (Cell n univ → ℝ)),
        (∀ i, AnalyticAt ℝ (F i) 0) →
        (∀ i, ∀ᶠ z in 𝓝 (0:ℝ), F i (z,0) = value (x i) z) →
        (∀ i j, ∀ᶠ s in 𝓝[≠] (0:ℝ),
          (tangent (chart p univ) (F i (s * α i j,s))).range ≤ M) →
        r * (1 + ∑ i, (n i - 1)) ≤ finrank ℝ M) := by
  obtain ⟨x,hx⟩ := Pair.Block.unrestricted_tangents p hd hn hr hg
  obtain ⟨y,hy⟩ := reindex hb _ x hx
  refine (contact_dimension _ (tangent_poly (chart p univ)) h hy).mono ?_
  intro u hu F M hf he hm
  have H := hu F M hf he hm
  rwa [hb,show finrank ℝ (Tang (Coord p univ)) = 1 + ∑ i, (n i - 1) by
    simp [Tang,Pt,finrank_prod]] at H

end RankCompetition.TR05.Jet
