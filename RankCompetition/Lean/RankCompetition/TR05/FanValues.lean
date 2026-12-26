module

public import RankCompetition.TR05.FanTile
public import RankCompetition.TR05.FanCover

/-!
The projection kills each actor. Every projected value within
distance two of an actor that does not vanish is one of its own
signed terminal values.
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
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Tile

variable {a : Words I A B → Cell n S} (T : Tile a) (p : Full n) (f : A → B × Bool)

theorem by_tip (i : A) :
    T.net.project p f (Vertices.point (chart p S) (T.tip i)) = mark (f i) := by
  rw [Net.proj]
  exact T.net.at_color f (.inl i)

theorem source (j : I) (x : Cell n S) (hx : Close x (a (.inl j)))
    (h : x ∈ Set.range T.net.atSite) :
    ∃ i, T.owner i = j ∧ T.tip i = x := by
  obtain ⟨w,rfl⟩ := h
  have he := T.code.agrees (T.located w) hx
  rcases w with i|v
  · exact ⟨i,Sum.inl.inj he,rfl⟩
  simp [idx] at he

theorem black (j : I) :
    T.net.project p f (Vertices.point (chart p S) (a (.inl j))) = 0 := by
  rw [Net.proj]
  apply Net.away
  intro h
  obtain ⟨i,rfl,hi⟩ := T.source j _ (Close.refl _) h
  exact T.off _ hi

theorem confined (j : I) (x : Cell n S) (hx : Close x (a (.inl j))) (b : B)
    (h : ∀ i, T.owner i = j → (f i).1 ≠ b) :
    T.net.project p f (Vertices.point (chart p S) x) b = 0 := by
  by_cases ha : x ∈ Set.range T.net.atSite
  · obtain ⟨i,hi,rfl⟩ := T.source j _ hx ha
    rw [T.by_tip,mark,sign]
    split <;> simp [off_delta (h i hi).symm]
  rw [Net.proj,Net.away _ _ ha]
  rfl

end Tile

end RankCompetition.TR05.Fan
