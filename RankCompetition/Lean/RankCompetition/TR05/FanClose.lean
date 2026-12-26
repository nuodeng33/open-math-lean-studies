module

public import RankCompetition.TR05.FanNet
public import RankCompetition.TR05.FanNeighbor

/-!
Distances of at most two to a reference word suffice for the
base point, its first neighbors and all second-order terms.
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

def Close (x y : Cell n S) := ∃ F : Finset S, F.card ≤ 2 ∧ ∀ j ∉ F, x j = y j

theorem Close.refl (x : Cell n S) : Close x x := ⟨∅,by simp,by simp⟩

theorem Close.near (p : Full n) (x : Cell n S) (k : Coord p S) :
    Close (star p x k) x :=
  ⟨{k.1},by simp,fun _ h => star_off _ _ _ (by simpa using h)⟩

theorem Close.low (p : Full n) (x : Cell n S) (h : ((chart p S).mask x).card ≤ 2) :
    Close x (origin p S) := by
  change (mask p S x).card ≤ 2 at h
  obtain ⟨h₁,h₂,h₃⟩ := bij p S x
  rw [card_nbij _ h₁ h₂ h₃] at h
  exact ⟨Block.moved p S x,h,fun _ h' => by simpa [Block.moved,origin] using h'⟩

def Code (a : I → Cell n S) :=
  ∀ x y z : I, x ≠ y → x ≠ z → ∀ F : Finset S, F.card ≤ 6 →
    ∃ j ∉ F, a x j ≠ a y j ∧ a x j ≠ a z j

namespace Code

variable {a : I → Cell n S} {i j k : I} {x y z : Cell n S}

theorem away (ha : Code a) (hx : Close x (a i)) (hy : Close y (a j))
    (hz : Close z (a k)) (he : Box y z x) : i = j ∨ i = k := by
  by_contra! hn
  obtain ⟨F,hF,hx⟩ := hx
  obtain ⟨G,hG,hy⟩ := hy
  obtain ⟨H,hH,hz⟩ := hz
  have hm : (F ∪ G ∪ H).card ≤ 6 := by
    have := card_union_le (F ∪ G) H
    have := card_union_le F G
    omega
  obtain ⟨t,ht,h₁,h₂⟩ := ha i j k hn.1 hn.2 _ hm
  simp only [mem_union,not_or] at ht
  specialize he t
  rw [hx t ht.1.1,hy t ht.1.2,hz t ht.2] at he
  exact he.elim h₁ h₂

theorem agrees (ha : Code a) (hx : Close x (a i)) (hy : Close x (a j)) : i = j :=
  (ha.away hx hy hy (fun _ => .inl rfl)).elim id id

end Code

end RankCompetition.TR05.Fan
