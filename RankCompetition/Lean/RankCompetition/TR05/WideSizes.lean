import RankCompetition.TR05.FourAll
import RankCompetition.TR05.BandWindow

/-!
Sufficient ranges depending only on the order, a common lower
bound b on the sizes and a common upper bound. The factor sizes
and rank can vary independently inside these ranges, subject to
the original generic complex identifiability hypothesis.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence.Band Confluence.Band.Envelope

variable {b : ℕ}

theorem all_in_interval (hd : 4 ≤ d) (hb : 2 ≤ b) (hn : ∀ i, b ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hc : ∀ i, (∀ j, n j ≤ n i) →
      Pack (n i) b ((d-1)*(b-1)) (b^(d-1))) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ n ⟨⟨0,by omega⟩,mem_univ _⟩
  have hu : ∀ j, n j ≤ n i := fun j => hi j (mem_univ _)
  apply split_axis hd (fun j => hb.trans (hn j)) hr hg i
  apply flat (by omega : 1 ≤ b) (hn i) hn hu
  simpa using hc i hu

/-- For example, at order four any mix of dimensions from 70 through
207 is covered. At order five the interval from 12 through 73 works. -/
theorem mode_interval (h : Base (d-1) b) (hn : ∀ i, b ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hu : let t := (d-1)*(b-1); ∀ i, 4*t*(n i+t) ≤ b^(d-1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hd : 4 ≤ d := by unfold Base at h;omega
  have hb : 2 ≤ b := by unfold Base at h;omega
  exact all_in_interval hd hb hn hr hg
    (fun i _ => from_base (by omega) (hn i) h.room h.test (hu i))

/-- The bound on each mode now grows exponentially in the order.
The lower endpoint stays at two. -/
theorem exponential_sizes (hd : 11 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hu : ∀ i, 4*(d-1)*(n i+(d-1)) ≤ 2^(d-1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases hx : ∀ i, n i ≤ 4
  · exact four_all (by omega) hn hr hg hx
  apply all_in_interval (by omega) le_rfl hn hr hg
  intro i hi
  have hm : 4 ≤ n i := by
    by_contra! he
    exact hx (fun j => (hi j).trans he.le)
  simpa using from_two (by omega : 10 ≤ d-1) hm (hu i)

end RankCompetition.TR05
