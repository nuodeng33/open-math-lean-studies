module

public import RankCompetition.TR05.JetClusterMidEvenPrice
public import RankCompetition.TR05.JetClusterMidEvenCounts

/-! Convert all capacity comparisons into the required plan. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

theorem rest_price (i : Fin (A-2*s)) : G.enough (G.rest i) := by
  have hi : 2*s ≤ (G.rest i).val := by dsimp only [rest];omega
  obtain ⟨hw,hc⟩ := G.inbound (G.f (G.rest i))
  have hm := G.spread
  have ha := G.h.six
  have hq := G.h.wide
  have hp := G.push_le i
  have hr := G.h.room
  have hs := G.area.1
  have hg : q ≤ A*q := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨h₁,h₂⟩ := G.idle_size _ (G.pass _ hi)
  rw [G.f.symm_apply_apply] at h₂
  have h₃ : capacity s k (G.f (G.rest i)) q q ≤ q := by
    unfold capacity
    split_ifs <;> omega
  have h₄ : capacity s k (G.f (G.rest i)) (q-s) (q-s+2*G.p.x) ≤ q-s+2*G.push i := by
    simp only [capacity,G.after,rest,push]
    split_ifs <;> omega
  have hv : G.baseCost i (fun n => n^2) = q+2*G.push i := by
    norm_num [baseCost]
    omega
  rw [enough,h₁,h₂,G.from_rest i (fun n => n^2),hv]
  omega

include G in
theorem ready :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T),
      D.Ready (2*q) (2*q+A-1) (A*q+s) := by
  refine Batches.build G.batches G.f G.diff (size q s)
    (fun i => fromRow G.batches i (fun z => z.n^2))
    (fun i => toRow G.batches i Batch.n)
    (fun i => toRow G.batches i (fun z => (z.n-1)^2))
    G.mass G.fewer (fun i => ⟨G.source i,rfl,rfl,rfl⟩) ?_ G.check
  intro r
  obtain ⟨i,rfl⟩ := G.f.surjective r
  rw [G.f.symm_apply_apply]
  change G.enough i
  rcases G.cases i with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · exact G.low_price j
  · exact G.high_price j
  exact G.rest_price j

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
