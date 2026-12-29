import RankCompetition.TR05.JetTerminalWitness
import RankCompetition.TR05.JetTerminalThree
import RankCompetition.TR05.JetBelow
import RankCompetition.TR05.Grouped
import RankCompetition.TR05.JetTriangleResult

/-!
All three-way formats with one axis of size at most three, for every admissible rank.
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

theorem three_short_long (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x=3) (hy : 3≤v T.y) (hz : v T.y+2≤v T.z) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  have ht : r ≤ 3*v T.y*v T.z/(v T.y+v T.z+1) := by
    have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,hx,
      show 1+((3-1)+(v T.y-1)+(v T.z-1))=v T.y+v T.z+1 by omega] at hu
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hu
  obtain ⟨D,H⟩ := Terminal.three _ _ hy hz (h.trans_le ht)
  let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
  let B := MaxAxis.flip23 (MaxAxis.flip12 T)
  let e : Fin 3 ≃ Fin (v B.z) := Fintype.equivFinOfCardEq (by rw [Fintype.card_fin]; exact hx.symm)
  obtain ⟨f,hf⟩ := Terminal.witness B p (hn T.y) (by exact show v T.y ≤ v T.z by omega) e H
  apply below le_rfl hn hr hg H.pos (ht.trans_eq H.count.symm) _ f
  · rwa [H.count]
  rw [H.card,H.count]
  exact H.fewer

variable {v : Fin 3 → ℕ}

/-- No upper bound on either of the remaining dimensions or on the
admissible rank. The short axis need not be specified in advance. -/
theorem short_axis (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (hs : ∃ i, v i ≤ 3) :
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
  have hm := hn T.x
  rcases hm.eq_or_lt with h|h
  · have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,← h,
      show 1+((2-1)+(v T.y-1)+(v T.z-1))=v T.y+v T.z by omega] at hu
    have hu' : r ≤ v T.z :=
      Nat.le_of_mul_le_mul_right
        (hu.trans (by rw [show 2*v T.y*v T.z=v T.z*(v T.y+v T.y) by ring]
                      exact Nat.mul_le_mul_left _ (by omega))) (by omega)
    exact one_large_dichotomy le_rfl hn hr hg T.z hu'
  by_cases hlarge : v T.y+2 ≤ v T.z
  · exact three_short_long hn hr hg T (by omega) (by omega) hlarge
  apply triangle_three hn hr hg
  intro j
  have := (he j).2
  have hsum : (∑ k, v k) = v T.x+v T.y+v T.z := by
    rw [← sum_attach]
    simp [attach_eq_univ,T.all,T.xy,T.xz,T.yz,add_assoc]
  omega

end RankCompetition.TR05.Jet
