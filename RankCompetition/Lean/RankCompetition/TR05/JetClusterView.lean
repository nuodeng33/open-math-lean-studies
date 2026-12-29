module

public import RankCompetition.TR05.JetClusterData
public import RankCompetition.TR05.JetTerminalTogetherPoly

/-!
All clusters that reach one row, and simultaneous rank at common seeds.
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
variable (D : Plan I T) (i : I)

structure View (z : T → Seed A B) (W : Space A B) : Prop where
  line : ∀ t p, p<D.n t → Circuit.line (z t) p ∈ W
  ownX : ∀ t, D.src t=i → ∀ p < D.n t, ∀ v, outer (dx (z t) p) v ∈ W
  ownY : ∀ t, D.src t=i → ∀ p < D.n t, ∀ u, outer u (dy (z t) p) ∈ W
  main : ∀ s t, D.f (D.src s)=i → D.f (D.src t)=i → s≠t →
    ∀ p < D.n s, ∀ q < D.n t, outer (dx (z s) p) (dy (z t) q) ∈ W
  side : ∀ t, D.finalRow t=i → ∀ p q, p+1 < D.n t → q+1 < D.n t → shift (z t) p q ∈ W

def least (z : T → Seed A B) : Space A B where
  carrier := {x | ∀ W, D.View i z W → x∈W}
  zero_mem' := fun W _ => W.zero_mem
  add_mem' := fun hx hy W h => W.add_mem (hx W h) (hy W h)
  smul_mem' := fun c _ hx W h => W.smul_mem c (hx W h)

theorem use_all (z : T → Seed A B) : D.View i z (D.least i z) where
  line := fun t p hp _ h => h.line t p hp
  ownX := fun t e p hp v _ h => h.ownX t e p hp v
  ownY := fun t e p hp u _ h => h.ownY t e p hp u
  main := fun s t hs ht ne p hp q hq _ h => h.main s t hs ht ne p hp q hq
  side := fun t e p q hp hq _ h => h.side t e p q hp hq

variable [Fintype A] [Fintype B]
open Terminal.Sections

theorem firm_view (z : T → Seed A B) : D.View i z (firm (D.least i) z) := by
  constructor
  · exact fun t p hp => ⟨fun y => Circuit.line (y t) p,Terminal.Sections.radial _ _,rfl,
      fun y => (D.use_all i y).line _ _ hp⟩
  · exact fun t e p hp v => ⟨fun y => outer (dx (y t) p) v,Layout.play (left _ _) (fun _ => .const _),
      rfl,fun y => (D.use_all i y).ownX _ e _ hp _⟩
  · exact fun t e p hp v => ⟨fun y => outer v (dy (y t) p),Layout.play (fun _ => .const _) (right _ _),
      rfl,fun y => (D.use_all i y).ownY _ e _ hp _⟩
  · exact fun s t hs ht ne p hp q hq =>
      ⟨fun y => outer (dx (y s) p) (dy (y t) q),Layout.play (left _ _) (right _ _),
       rfl,fun y => (D.use_all i y).main _ _ hs ht ne _ hp _ hq⟩
  intro t e p q hp hq
  refine ⟨fun y => shift (y t) p q,?_,rfl,fun y => (D.use_all i y).side _ e p q hp hq⟩
  exact PMap.sub (Layout.play (left _ _) (right _ _)) (Layout.play (left _ _) (right _ _))

theorem shared [Fintype I] (D : Plan I T) (c : I → ℕ)
    (h : ∀ i, ∃ z : T → Seed A B, c i ≤ finrank ℝ (D.least i z)) :
    ∃ z : T → Seed A B, ∀ i, c i ≤ finrank ℝ (D.least i z) := by
  apply common D.least c
  intro i
  obtain ⟨z,hz⟩ := h i
  exact ⟨z,hz.trans (Submodule.finrank_mono (fun _ hv => hv _ (D.firm_view i z)))⟩

end Plan

end Cluster

end RankCompetition.TR05.Jet
