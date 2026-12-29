import RankCompetition.TR05.JetEdgeAxes
import RankCompetition.TR05.JetBinomialMark6_6_23_25
import RankCompetition.TR05.JetBinomialMark6_6_24_25
import RankCompetition.TR05.JetTerminalFlexSix

/-!
All three-way dimensions with a factor of size at most six.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {v : Fin 3 → ℕ}

theorem short_six_long (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x=6) (hy : 6≤v T.y) (hz : v T.y+6≤v T.z) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  let m := 6*v T.y*v T.z/(v T.y+v T.z+4)
  have ht : r ≤ m := by
    have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,hx,
      show 1+((6-1)+(v T.y-1)+(v T.z-1))=v T.y+v T.z+4 by omega] at hu
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hu
  by_cases he : v T.y=6 ∧ (v T.z=23 ∨ v T.z=24)
  · let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
    let B := MaxAxis.flip23 (MaxAxis.flip12 T)
    have hw : ExistsAt p univ m 1 := by
      apply Binomial.triple p B (hr.trans ht)
      change Binomial.Certified ![v T.x,v T.y,v T.z] m
      unfold m
      rw [hx,he.1]
      rcases he.2 with h₂ | h₂
      · rw [h₂]
        exact Binomial.Mark6_6_23_25.result
      rw [h₂]
      exact Binomial.Mark6_6_24_25.result
    exact Twin.use_reach p le_rfl hn hr hg ⟨_,_,ht,hw⟩
  apply of_flexible hn hr hg T (by omega) ht
  rw [hx]
  exact Terminal.six_exact hy hz rfl (h.trans_le ht) he

/-- No condition on the other two dimensions or on the rank beyond
the hypotheses of the original problem. -/
theorem short_six (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (hs : ∃ i, v i ≤ 6) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  obtain ⟨T,hx,hy⟩ := MaxAxis.order v (show (univ : Finset (Fin 3)).card=3 by simp)
  have he (i) : v T.x ≤ v i ∧ v i ≤ v T.z := by
    let u : ↥(univ : Finset (Fin 3)) := ⟨i,mem_univ _⟩
    have hb := mem_univ u
    rw [T.all,mem_insert,mem_insert,mem_singleton] at hb
    change v T.x ≤ v u.val ∧ v u.val ≤ v T.z
    rcases hb with h|h|h <;> rw [h] <;> omega
  obtain ⟨i,hi⟩ := hs
  have hi' := (he i).1
  by_cases h : v T.x ≤ 5
  · exact short_five hn hr hg ⟨_,h⟩
  by_cases hlarge : v T.y+6 ≤ v T.z
  · exact short_six_long hn hr hg T (by omega) (by omega) hlarge
  exact Edge.triangle le_rfl hn hr hg T (fun j => (he j).2) (by omega)

end RankCompetition.TR05.Jet
