module

public import RankCompetition.TR05.JetDuoLocal
public import RankCompetition.TR05.JetCircuitGeneric

/-!
Take all rank witnesses at common parameters for the paired jets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data
variable [Fintype A] [Fintype B] (D : Data I) (j : I)
open Circuit.Layout (play)

theorem holds (z : Key I → Seed A B) : D.View z j (firm (fun t => D.least t j) z) := by
  have hx (i : Key I) (k) (a) : IsPoly (fun y : Key I → Seed A B => dx (y i) k a) :=
    IsPoly.linear (⟨⟨fun y => dx (y i) k a,fun u v => by simp [dx]⟩,
      fun c u => by simp [dx]⟩ : (Key I → Seed A B) →ₗ[ℝ] ℝ)
  have hy (i : Key I) (k) (b) : IsPoly (fun y : Key I → Seed A B => dy (y i) k b) :=
    IsPoly.linear (⟨⟨fun y => dy (y i) k b,fun u v => by simp [dy]⟩,
      fun c u => by simp [dy]⟩ : (Key I → Seed A B) →ₗ[ℝ] ℝ)
  constructor
  · intro i k hk
    refine ⟨fun t => line (t i) k,?_,rfl,fun t => (D.smallest t j).base _ _ hk⟩
    simp_rw [convolution]
    exact PMap.sum _ (z:=fun l y => outer (dx (y i) l) (dy (y i) (k-l)))
      (fun l _ => play (hx _ _) (hy _ _))
  · exact fun i hi k h v => ⟨fun y => outer (dx (y i) k) v,play (hx i k) (fun _ => .const _),rfl,
      fun y => (D.smallest y j).selfX _ hi _ h v⟩
  · exact fun i hi k h u => ⟨fun y => outer u (dy (y i) k),play (fun _ => .const _) (hy i k),rfl,
      fun y => (D.smallest y j).selfY _ hi _ h u⟩
  · intro i h k l hk hl
    refine ⟨fun y => shift (y i) k l,?_,rfl,fun y => (D.smallest y j).move _ h _ _ hk hl⟩
    exact PMap.sub (play (hx i _) (hy i _)) (play (hx i _) (hy i _))
  · exact fun i ht k hk l hl => ⟨fun y => outer (dx (y (P i)) k) (dy (y (Q i)) l),
      play (hx _ _) (hy _ _),rfl,fun y => (D.smallest y j).pq _ ht _ hk _ hl⟩
  exact fun i ht k hk l hl => ⟨fun y => outer (dx (y (Q i)) k) (dy (y (P i)) l),
    play (hx _ _) (hy _ _),rfl,fun y => (D.smallest y j).qp _ ht _ hk _ hl⟩

theorem combined [Fintype I] (H : D.Valid a b r) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∃ z : Key I → Seed (Fin a) (Fin b),
      r*(Fintype.card I+(a+b-3)) + Fintype.card (Key I) ≤ ∑ j, finrank ℝ (D.least z j) := by
  obtain ⟨z,hz⟩ := common (fun i (z : Key I → Seed (Fin a) (Fin b)) => D.least z (D.second i))
    (D.charge a b r) (fun i => by
      obtain ⟨z,hz⟩ := local_bound H ha hab i
      exact ⟨z,hz.trans (Submodule.finrank_mono (fun _ h => h _ (D.holds _ z)))⟩)
  refine ⟨z,?_⟩
  rw [← global_load H ha hab,← Equiv.sum_comp (D.link.trans D.f) (fun j => finrank ℝ (D.least z j))]
  exact sum_le_sum (fun i _ => hz i)

end Data

end Duo

end RankCompetition.TR05.Jet
