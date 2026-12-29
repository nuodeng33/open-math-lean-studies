module

public import RankCompetition.TR05.JetClusterTotal
public import RankCompetition.TR05.JetClusterFill
public import RankCompetition.TR05.JetClusterActive

/-!
Meet the full rank target on all coefficient rows simultaneously.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Plan
variable [Fintype T] {D : Plan I T} (H : D.Ready a b r)
include H

theorem Ready.local_test (ha : 2≤a) (hab : a≤b) (i : I) :
    ∃ z : T → Seed (Fin a) (Fin b), D.weight a b r i ≤ finrank ℝ (D.least i z) := by
  obtain ⟨u,hu⟩ := H.left_axes (by omega) (by omega) i
  obtain ⟨x,hx⟩ := H.arrivals i
  obtain ⟨y,hy⟩ := H.internals i
  obtain ⟨z,he,hf,hg,h₀⟩ := H.arrange i u x y
  have h₁ := (hu z he).join (hx z hf) (by
    intro p q hp hq
    rcases hp with h|h
    · exact hq.1.not_ge h
    exact hq.2.2.not_ge h)
  have h₂ := h₁.join (hy z hg) (by
    intro p q hp hq
    rcases hp with (h|h)|h
    · exact hq.1.not_ge h
    · have := hq.2
      unfold tailSlot at this
      omega
    exact hq.2.not_ge h.2.1)
  have hr : (D.size i+D.prior i+D.width i) + ∑ t ∈ (D.used i)ᶜ, D.n t = r := by
    have h := sum_add_sum_compl (D.used i) D.n
    rw [H.total,used,sum_union (H.separate₁ i),sum_union (H.separate₀ i)] at h
    exact h
  let n := a*b-(a-D.size i)*(b-D.size i) + (D.prior i+D.forward i) + (D.width i+D.inward i)
  have heq : n + ∑ t ∈ (D.used i)ᶜ, D.n t = D.weight a b r i := by
    unfold n weight
    omega
  obtain ⟨w,hw,_⟩ := D.fill i z (D.used i)ᶜ (fun _ h => mem_compl.mp h)
    (fun _ h => h₀ _ (mem_compl.mp h)) h₂.rank (by
      rw [heq,Fintype.card_fin,Fintype.card_fin];exact H.bounded i)
  exact ⟨w,heq.ge.trans hw⟩

theorem Ready.combined [Fintype I] (ha : 2≤a) (hab : a≤b) :
    ∃ z : T → Seed (Fin a) (Fin b), r*(Fintype.card I+(a+b-3))+Fintype.card T ≤
      ∑ i, finrank ℝ (D.least i z) := by
  obtain ⟨z,hz⟩ := D.shared (D.weight a b r) (H.local_test ha hab)
  rw [← H.total_weight ha hab]
  exact ⟨z,sum_le_sum (fun i _ => hz i)⟩

end Plan

end Cluster

end RankCompetition.TR05.Jet
