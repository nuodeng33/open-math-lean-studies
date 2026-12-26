module

public import RankCompetition.TR05.TwinDiagonal
public import RankCompetition.TR05.TwinCross
public import RankCompetition.TR05.TwinExterior

/-!
The active terms are recovered from the two slices after deleting
all coordinates reserved for the external pairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

namespace Frame
variable (s : Frame A B I) [Fintype I] (v : I → Node A B) (u : I → Bool → Coeff)

theorem recover (hs : s.Silent v u) (hg : ∀ i, s.gauge i (v i) = 0) :
    v = 0 ∧ u = 0 := by
  have hd (i) := s.diagonal v u hs i (hg i)
  refine ⟨?_,funext fun i => (hd i).1⟩
  funext i
  have he : ((v i).1.1 (s.a.p i),(v i).2.1 (s.b.p i),(v i).1.2 (s.a.p i),
      (v i).1.2 (s.a.q i),(v i).2.2 (s.b.p i)) = ((0:ℝ),0,0,0,0) := hg i
  simp only [Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  obtain ⟨_,h₆,h₇,h₈⟩ := hd i
  have hA (x) : (v i).1.1 x = 0 ∧ (v i).1.2 x = 0 := by
    rcases s.a.trichotomy x with h | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact s.outer_a v u hs i h
    · by_cases hj : j = i
      · subst j;exact ⟨h₁,h₃⟩
      obtain ⟨ha,hb,_⟩ := s.cross v u hs hj
      exact ⟨ha,hb⟩
    by_cases hj : j = i
    · subst j;exact ⟨h₆,h₄⟩
    obtain ⟨_,_,ha,hb,_⟩ := s.cross v u hs hj
    exact ⟨ha,hb⟩
  have hB (y) : (v i).2.1 y = 0 ∧ (v i).2.2 y = 0 := by
    rcases s.b.trichotomy y with h | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact s.outer_b v u hs i h
    · by_cases hj : i = j
      · subst j;exact ⟨h₂,h₅⟩
      obtain ⟨_,_,_,_,ha,hb,_⟩ := s.cross v u hs hj
      exact ⟨ha,hb⟩
    by_cases hj : i = j
    · subst j;exact ⟨h₇,h₈⟩
    obtain ⟨_,_,_,_,_,_,ha,hb⟩ := s.cross v u hs hj
    exact ⟨ha,hb⟩
  exact Prod.ext (Prod.ext (funext fun x => (hA x).1) (funext fun x => (hA x).2))
    (Prod.ext (funext fun y => (hB y).1) (funext fun y => (hB y).2))

end Frame

end RankCompetition.TR05.Twin
