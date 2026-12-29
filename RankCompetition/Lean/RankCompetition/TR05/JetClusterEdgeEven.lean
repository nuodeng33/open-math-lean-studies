module

public import RankCompetition.TR05.JetClusterEdgeEvenItem
public import RankCompetition.TR05.JetClusterEdgeEvenPrice

/-! Even middle sizes at the upper edge with isolated high rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.TR05.Jet.Cluster

theorem edge_even_three {A q s : ℕ} (ha : 6 ≤ A) (hq : 3*A ≤ q)
    (hs : 0 < s) (hsl : 4*s < A) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T), D.Ready (2*q) (2*q+A-1) (A*q+s) := by
  let H : EdgeEven.Limits A q s := ⟨ha,hq,hs,hsl⟩
  exact Batches.build H.data (EdgeEven.cycle A) H.different
    (EdgeEven.size q s) (EdgeEven.squares q s)
    (fun i => Batches.toRow H.data i Batches.Batch.n)
    (fun i => Batches.toRow H.data i (fun z => (z.n-1)^2))
    H.counts.1 H.counts.2 (fun i => ⟨(H.source i).1,(H.source i).2,rfl,rfl⟩)
    H.limits H.item

theorem edge_even_general {A q s : ℕ} (ha : 6 ≤ A) (hq : 6*A ≤ q)
    (hs : 0 < s) (hsl : 4*s < A) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T), D.Ready (2*q) (2*q+A-1) (A*q+s) :=
  edge_even_three ha (by omega) hs hsl

end RankCompetition.TR05.Jet.Cluster
