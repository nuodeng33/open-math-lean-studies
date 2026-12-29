import RankCompetition.TR05.JetRows
import RankCompetition.TR05.JetBelow

/-!
A row-by-row criterion for the two original expectations. The smaller
tensor formats need no identifiability assumption, and their block
dimensions may vary from one row to the next.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ} {I : Type} [Fintype I] {b : I → ℕ}

theorem of_frame (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hb : ∀ j, 0 < b j) (hs : r ≤ ∑ j, b j)
    (hl : Fintype.card I < ∑ j, b j) (hf : FullFrame (chart p univ) b) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨S,u,hu,he,hj,hw⟩ := shrink _ hb hr hs hl ((frame_iff _ hb).mp hf)
  rw [card_coord] at hw
  exact of_partition p hd hn hr hg u hu he hj hw

theorem of_rows (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (c : I → Fin (n i)) (hb : ∀ j, 0 < b j)
    (hs : r ≤ ∑ j, b j) (hl : Fintype.card I < ∑ j, b j)
    (hf : ∀ a, FullFrame (chart p (univ.erase i)) (localSize b (fiber c a)))
    (hc : ∀ a, demand (∑ j ∈ univ.erase i, (n j - 1)) b (fiber c a) ≤
      ∏ j ∈ univ.erase i, n j) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hh := add_mode p (notMem_erase i univ) c hb hf hc
  rw [insert_erase (mem_univ i)] at hh
  exact of_frame p hd hn hr hg hb hs hl hh

end RankCompetition.TR05.Jet
