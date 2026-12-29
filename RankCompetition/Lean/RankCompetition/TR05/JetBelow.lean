import RankCompetition.TR05.JetShrink
import RankCompetition.TR05.JetUnrestricted

/-!
One homogeneous coefficient witness certifies a whole interval of ranks.
Generic complex identifiability is needed only at the rank of the original question.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ} {I : Type} [Fintype I] {b : I → ℕ}

theorem below (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hb : ∀ j, 0 < b j) (hs : r ≤ ∑ j, b j)
    (hl : Fintype.card I < ∑ j, b j)
    (f : Arrays b (Digit n univ))
    (h : (∑ j, b j) * (∑ i, (n i - 1)) + Fintype.card I ≤
      finrank ℝ (columns (raw n univ) hb f)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  have ha := lifted p hb f h
  have hc : Fintype.card (Coord p univ) = ∑ i, (n i - 1) := by rw [card_coord]
  rw [← hc] at ha
  obtain ⟨S,c,hc',he,hj,hw⟩ := shrink _ hb hr hs hl ha
  rw [hc] at hw
  exact of_partition p hd hn hr hg c hc' he hj hw

theorem below_single (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    {m : ℕ} (hs : r ≤ m) (f : Digit n univ → Local m)
    (h : m * (∑ i, (n i - 1)) + 1 ≤
      finrank ℝ (columns (raw n univ) (b:=fun _ : Unit => m)
        (fun _ => by omega) (fun _ => f))) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  below hd hn hr hg (b := fun _ : Unit => m) (fun _ => by omega)
    (by simpa) (by rw [Fintype.card_unit,Fintype.sum_unique]; omega)
    (fun _ => f) (by rw [Fintype.card_unit,Fintype.sum_unique]; exact h)

end RankCompetition.TR05.Jet
