import RankCompetition.TR05.JetClusterEdge
import RankCompetition.TR05.JetClusterWitness
import RankCompetition.TR05.JetBinomialMark5_5_15_16
import RankCompetition.TR05.JetBinomialMark5_7_11_18
import RankCompetition.TR05.JetTerminalFlexMain
import RankCompetition.TR05.JetTerminalFlexFive

/-!
Three-way formats with a short axis of size five beyond the projective triangle condition.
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

theorem of_clusters (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hy : v T.y ≤ v T.z) {m : ℕ} (hm : r ≤ m)
    (ht : ∃ (J : Type) (_ : Fintype J) (D : Cluster.Plan (Fin (v T.x)) J), D.Ready (v T.y) (v T.z) m) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  obtain ⟨J,W,D,H⟩ := ht
  let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
  let B := MaxAxis.flip23 (MaxAxis.flip12 T)
  obtain ⟨f,hf⟩ := Cluster.witness B p (hn T.y) hy (Equiv.refl _) H
  apply below le_rfl hn hr hg H.pos (hm.trans_eq H.total.symm) _ f
  · rwa [H.total]
  rw [H.total]
  exact H.fewer

theorem short_five_long (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x=5) (hy : 5≤v T.y) (hz : v T.y+4≤v T.z) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  let m := 5*v T.y*v T.z/(v T.y+v T.z+3)
  have ht : r ≤ m := by
    have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,hx,
      show 1+((5-1)+(v T.y-1)+(v T.z-1))=v T.y+v T.z+3 by omega] at hu
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hu
  by_cases he : (v T.y=5 ∧ v T.z=15) ∨ (v T.y=7 ∧ v T.z=11)
  · let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
    let B := MaxAxis.flip23 (MaxAxis.flip12 T)
    have hw : Replicate.ExistsAt p univ m 1 := by
      apply Binomial.triple p B (hr.trans ht)
      change Binomial.Certified ![v T.x,v T.y,v T.z] m
      unfold m
      rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [hx,h₁,h₂]
        exact Binomial.Mark5_5_15_16.result
      rw [hx,h₁,h₂]
      exact Binomial.Mark5_7_11_18.result
    obtain ⟨I,U,b,hb,hm,_,hk,hf⟩ := hw
    exact of_frame p le_rfl hn hr hg hb (ht.trans_eq hm.symm) (hm.symm ▸ hk) hf
  rcases hz.eq_or_lt with he'|he'
  · apply of_clusters hn hr hg T (by omega) ht
    unfold m
    rw [hx,← he']
    exact Cluster.edge_ready _ hy (by omega)
  apply of_flexible hn hr hg T (by omega) ht
  rw [hx]
  exact Terminal.five_exact hy (by omega) rfl (h.trans_le ht) (fun g => he (.inl g))

end RankCompetition.TR05.Jet
