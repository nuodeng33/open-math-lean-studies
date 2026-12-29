import RankCompetition.TR05.JetTerminalFlexMain
import RankCompetition.TR05.JetTerminalMain

/-!
A dimension-only statement, independent of how the three factors are ordered.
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

/-- One factor of dimension at most four suffices, at all admissible ranks. -/
theorem short_four (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (hs : ∃ i, v i ≤ 4) :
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
  by_cases h : v T.x ≤ 3
  · exact short_axis hn hr hg ⟨_,h⟩
  by_cases hlarge : v T.y+3 ≤ v T.z
  · exact short_four_long hn hr hg T (by omega) (by omega) hlarge
  apply triangle_three hn hr hg
  intro j
  have := (he j).2
  have hsum : (∑ k, v k) = v T.x+v T.y+v T.z := by
    rw [← sum_attach]
    simp [attach_eq_univ,T.all,T.xy,T.xz,T.yz,add_assoc]
  omega

end RankCompetition.TR05.Jet
