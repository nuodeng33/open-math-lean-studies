import RankCompetition.TR05.JetTerminalFlexWitness
import RankCompetition.TR05.JetTerminalFlexFour
import RankCompetition.TR05.JetBinomialMark4_4_8_9
import RankCompetition.TR05.JetBinomialRealize
import RankCompetition.TR05.JetLiftMode
import RankCompetition.TR05.Grouped

/-!
The general asymmetric test and its four-row specialization beyond the triangle inequality.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {v : Fin 3 → ℕ}

theorem of_flexible (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hy : v T.y ≤ v T.z) {m : ℕ} (hm : r ≤ m)
    (ht : ∃ D : Terminal.Net (Fin (v T.x)), D.Flexible (v T.y) (v T.z) m) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  obtain ⟨D,H⟩ := ht
  let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
  let B := MaxAxis.flip23 (MaxAxis.flip12 T)
  obtain ⟨f,hf⟩ := Terminal.Net.Flexible.witness B p (hn T.y) hy (Equiv.refl _) H
  apply below le_rfl hn hr hg H.pos (hm.trans_eq H.count.symm) _ f
  · rwa [H.count]
  rw [H.count]
  exact H.fewer

theorem short_four_long (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x=4) (hy : 4≤v T.y) (hz : v T.y+3≤v T.z) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  have ht : r ≤ 4*v T.y*v T.z/(v T.y+v T.z+2) := by
    have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,hx,
      show 1+((4-1)+(v T.y-1)+(v T.z-1))=v T.y+v T.z+2 by omega] at hu
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hu
  by_cases he : v T.y=4 ∧ v T.z=8
  · let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
    let B := MaxAxis.flip23 (MaxAxis.flip12 T)
    have hw : Replicate.ExistsAt p univ 9 1 :=
      Binomial.triple p B (by decide) (by
        change Binomial.Certified ![v T.x,v T.y,v T.z] 9
        rw [hx,he.1,he.2]
        exact Binomial.Mark4_4_8_9.result)
    rw [he.1,he.2] at ht
    obtain ⟨I,U,b,hb,he',_,hk,hf⟩ := hw.down hr (by exact ht)
    exact of_frame p le_rfl hn hr hg hb he'.symm.le (he'.symm ▸ hk) hf
  apply of_flexible hn hr hg T (by omega) ht
  rw [hx]
  exact Terminal.four_exact hy hz rfl (h.trans_le ht) he

end RankCompetition.TR05.Jet
