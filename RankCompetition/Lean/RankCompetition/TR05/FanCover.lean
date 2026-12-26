module

public import RankCompetition.TR05.FanNet

/-!
All coordinate differences lie in the rank-one zero span. This
holds for both signs and for repeated targets among the input sites.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
namespace Net
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
  (P : Net n S A B) (p : Full n) (f : A → B × Bool) [Fintype B]

def OK (i : Sites A B) : Prop :=
  P.diff p f (P.atSite i) ∈ zeros (chart p S) (P.project p f)

theorem step {i j : Sites A B} (hi : i ≠ j) (ha : Alone P.atSite i j)
    (he : dye f i + dye f j = 0) (h : P.OK p f j) : P.OK p f i :=
  (Submodule.add_mem_iff_left _ h).mp (P.tie_diff p f hi ha he)

theorem cap (b : B × Bool) : P.OK p f (endpt b) := by
  have hh (a : B) : P.OK p f (endpt (a,false)) := by
    rw [OK,diff,P.at_color]
    change Vertices.point (chart p S) (P.atSite (endpt (a,false))) -
      P.adjuster p (delta a) ∈ _
    rw [adjuster_at,sub_self]
    exact zero_mem _
  obtain ⟨b,_|_⟩ := b
  · exact hh b
  exact P.step p f (by simp [endpt]) (P.ends b) (neg_add_cancel _) (hh b)

theorem middle (i : A) : P.OK p f (via i) :=
  P.step p f (by simp [via,endpt]) (P.far i (f i)) (neg_add_cancel _) (P.cap p f (f i))

theorem site (i : Sites A B) : P.OK p f i := by
  rcases i with i|i|b
  · exact P.step p f (by simp [via]) (P.near i) (add_neg_cancel _) (P.middle p f i)
  · exact P.middle p f i
  exact P.cap p f b

theorem total :
    (P.project p f).ker ≤ zeros (chart p S) (P.project p f) := by
  apply covers _ _ (P.adjuster p)
  intro q
  by_cases h : q ∈ Set.range P.atSite
  · obtain ⟨i,rfl⟩ := h
    rw [P.proj]
    exact P.site p f i
  rw [P.proj,P.away f h,map_zero,sub_zero]
  exact holds _ _ _ ((P.proj p f q).trans (P.away f h))

end Net

end RankCompetition.TR05.Fan
