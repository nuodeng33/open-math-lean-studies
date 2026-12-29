module

public import RankCompetition.TR05.JetCircuitBeside

/-!
A simultaneous lower bound for arbitrary layouts, including a corner shared by two incoming blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

namespace Layout
variable [Fintype I] {a b : ℕ} {L : Layout I} (H : L.Valid a b r)
    {i j k : I} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)

include H ha hb hab in
theorem far (ht : L.main i = j) (hm : L.marked k) (hs : L.side k = j)
    (hn : ¬(L.extra k = true ∧ L.size i + L.size j + 2 ≤ a))
    (x : Fin a) (y : Fin b) (h : L.pairRegion i j ha hb x y)
    (h' : rect (late ha) (late hb) (L.size k) (L.size k) x y) : False := by
  obtain ⟨hw,hc,_⟩ := H.secondary i k hm (ht.trans hs.symm)
  rw [hs] at hw hc
  rcases h with h|h
  · exact own_side hab (by omega) x y h h'
  rcases hc with he|⟨he,he',hb',hu⟩|hu
  · exact opposite (by omega) h.1.2 h'.2
  · exact h.2 he' hb' hu (meeting (by omega) h.1.1 h'.1) (meeting (by omega) h.1.2 h'.2)
  exact hn hu

include H ha hb hab in
theorem two_sources (ht : L.main i = j) (hm : L.marked k) (hs : L.side k = j) :
    ∃ z : I → Seed (Fin a) (Fin b), L.burden a b r j ≤ finrank ℝ (L.least z j) := by
  have hij : i ≠ j := ht ▸ (H.different i).symm
  have hkj : k ≠ j := hs ▸ (H.apart k hm).1.symm
  have hki : k ≠ i := by
    rintro rfl
    exact (H.apart k hm).2 (hs.trans ht.symm)
  let U := L.extra k = true ∧ L.size i + L.size j + 2 ≤ a
  let v := if U then sample (corner ha (L.s k)) (corner hb (L.s k)) (L.s k)
    else sample (late ha) (late hb) (L.s k)
  let z (t : I) := if t=j then L.here j ha hb else if t=i then L.entry i j ha hb else
    if t=k then v else 0
  have h := start_pair H ha hb hab (z:=z) ht (by simp [z]) (by simp [z,hij])
  obtain ⟨hw,_,hc⟩ := H.secondary i k hm (ht.trans hs.symm)
  rw [hs] at hw hc
  have hz : z k = v := by simp [z,hkj,hki]
  have hp : L.used a b j + (L.size i + L.primary i) + (L.size k + L.second k) ≤
      finrank ℝ (L.least z j) := by
    by_cases hU : U
    · have hb' : L.bypass k = false := by
        by_contra! hn
        have := H.noBoth k (by simpa using hn)
        exact Bool.false_ne_true (this.symm.trans hU.1)
      exact beside hab hU.1 hs hb' hw hU.2 (by simpa only [v,ite_eq_left hU] using hz) h
    have h' := (L.smallest z j).other (i:=k) (x:=late ha) (y:=late hb)
      (by simpa only [v,ite_eq_right hU] using hz) (H.core k) (H.noBoth k) hs hm
      (late_distinct (by omega)) (late_distinct (by omega))
    exact (h.join h' (far H ha hb hab ht hm hs hU)).rank
  have he := exact_width (a:=a) (b:=b) (L:=L) j
  refine finish_others z {k,i,j} ?_ hp ?_ ?_
  · intro t hu
    simp at hu
    simp [z,hu]
  · have hq := sum_add_sum_compl {k,i,j} L.size
    rw [H.count,sum_insert (by simp [hki,hkj]),sum_insert (by simp [hij]),sum_singleton] at hq
    rw [yes_side H ht hm hs]
    omega
  rw [yes_side H ht hm hs]
  omega

include H ha hb hab in
theorem local_stock (j : I) :
    ∃ z : I → Seed (Fin a) (Fin b), L.burden a b r j ≤ finrank ℝ (L.least z j) := by
  by_cases h : ∃ k, L.marked k ∧ L.side k = j
  · obtain ⟨k,hk,he⟩ := h
    exact two_sources H ha hb hab (L.main.apply_symm_apply j) hk he
  exact one_source H ha hb hab (L.main.apply_symm_apply j) h

end Layout

end Circuit

end RankCompetition.TR05.Jet
