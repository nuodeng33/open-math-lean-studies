module

public import RankCompetition.TR05.JetTerminalFlexRaised

/-!
Only the difference between total and auxiliary ranks matters, including when the projection is not onto.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable {T : Type} {F : Finset I} {W : ℝ → Bands I A B} {j : I}
    {z : Seed A B} {U : Space A B}

theorem accept_first {v : Board (↥F) A N × Grid A B} (h : v ∈ accept F z W j U N) :
    send F z N v.1 ∈ special W := by
  obtain ⟨b,_,X,Y,hb⟩ := h
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  exact ⟨_,(((PMap.const (send F z N v.1)).add
    (PMap.smul e (PMap.const (place j (v.2-b))))).add
    (PMap.smul (e.pow 2) (PMap.const X))).add
    (PMap.smul (e.pow 3) (PMap.const Y)),by simp,hb⟩

theorem accept_last (hle : shown W j ≤ U) :
    back (accept F z W j U N) ≤ U := by
  intro v hv
  obtain ⟨b,hb,x,y,hx⟩ := hv
  apply (U.sub_mem_iff_left hb).mp
  apply hle
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  refine ⟨_,((PMap.const (place j (v-b))).add (PMap.smul e (PMap.const x))).add
    (PMap.smul (e.pow 2) (PMap.const y)),by simp,fun t ht => ?_⟩
  apply ((W t).smul_mem_iff ht).mp
  have hg := hx t ht
  change send F z N 0 + t • place j (v-b) + t^2 • x + t^3 • y ∈ W t at hg
  rw [map_zero,zero_add] at hg
  rw [smul_add,smul_add,← mul_smul,← mul_smul,← pow_two,← pow_succ']
  exact hg

variable [Fintype I] [Fintype A] [Fintype B] {D : Net I} {x : I → Seed A B}

theorem Streams.aggregate (h : D.Streams x W) (hi : ∀ i, i ∉ D.F i) :
    (∑ i, finrank ℝ (D.frame i x)) ≤ finrank ℝ (special W) +
      ∑ i, finrank ℝ (Board (↥(D.F i)) A (D.n i)) := by
  have ht := D.fee x (special W) (fun i => D.frame i x) (by
    rintro i _ ⟨v,hv,rfl⟩
    exact accept_first (h.compare (hi i) hv))
  have hj : ∑ j, finrank ℝ (D.raised x W j) ≤ finrank ℝ (D.raiseSpace x (special W)) :=
    separate_rows (D.raised x W) _ (fun _ => le_rfl)
  rw [← Equiv.sum_comp D.f (fun j => finrank ℝ (D.raised x W j))] at hj
  apply le_trans _ ht
  apply le_trans _ (Nat.add_le_add_right hj _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he : back (D.frame i x) ≤ D.raised x W (D.f i) :=
    (Submodule.comap_mono (h.compare (hi i))).trans (accept_last (D.shown_raised x W _))
  rw [balance,add_comm]
  exact Nat.add_le_add_right (Submodule.finrank_mono he) _

end Net

end Terminal

end RankCompetition.TR05.Jet
