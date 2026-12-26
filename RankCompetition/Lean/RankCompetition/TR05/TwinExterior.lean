module

public import RankCompetition.TR05.TwinPlaces

/-!
Primary coordinates in the two slices separately determine both
unknowns in any exterior transverse position.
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

theorem outer_a (hs : s.Silent v u) (i : I) {x : A} (hx : s.a.out x) :
    (v i).1.1 x = 0 ∧ (v i).1.2 x = 0 := by
  have hp : ¬s.Free x (s.b.p i) := fun h => h.2.1 i rfl
  have he (e : Bool) := s.single v u x (s.b.p i) e i (fun l _ => hx l) (by intro l h;simp [h])
  have hu := hs x _ hp false
  have hv := hs x _ hp true
  simp [he,entry,radial,base,edge,node,Side.single,rise,spike,(hx i).1,(hx i).2,
    first,second] at hu hv
  exact ⟨by simpa [hu] using hv,hu⟩

theorem outer_b (hs : s.Silent v u) (i : I) {y : B} (hy : s.b.out y) :
    (v i).2.1 y = 0 ∧ (v i).2.2 y = 0 := by
  have hp : ¬s.Free (s.a.p i) y := fun h => h.1 i rfl
  have he (e : Bool) := s.single v u (s.a.p i) y e i (by intro l h;simp [h]) (fun l _ => hy l)
  have hu := hs _ y hp false
  have hv := hs _ y hp true
  simp [he,entry,radial,base,edge,node,Side.single,rise,spike,(hy i).1,(hy i).2,
    first,second] at hu hv
  exact ⟨by simpa [hu] using hv,hu⟩

end Frame

end RankCompetition.TR05.Twin
