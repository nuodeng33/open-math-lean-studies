import WeaveBlock
import Mathlib.Data.Fintype.Sigma

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*}
def Within (color : I → C) (s : Set C) := {i | color i ∈ s}

theorem specified {F : ℤ} (hf : 1 ≤ F) (b : I → B) (color : I → C)
    (hb : ∀ i, ∃ j, b j = b i ∧ i ≠ j) :
    ∃ (d : I → ℤ) (R : ℤ), (∀ i, 2 ≤ d i) ∧ 0 < R ∧
      ∀ L, R ≤ L → L ≤ F*R → ∀ s : Set C,
        CurveArises d (Within color s) L ↔ ∃ i, ∀ j, b j = b i → color j ∈ s := by
  classical
  obtain ⟨d,R,hp,hr,h⟩ := curveSupports hf (edgeVector b) (nonzeroColumn hb)
  refine ⟨d,R,hp,hr,?_⟩
  intro L hl hu s
  exact (h L hl hu (Within color s)).trans (allOrNone _ _)

abbrev Inc (e : B → Finset C) := Σ b : B, {c // c ∈ e b}

def colorOf {e : B → Finset C} (i : Inc e) : C := i.2.val

theorem secondVertex {e : B → Finset C} (he : ∀ b, 1 < (e b).card) (i : Inc e) :
    ∃ j : Inc e, j.fst = i.fst ∧ i ≠ j := by
  rcases i with ⟨b,x⟩
  obtain ⟨y,hy,hne⟩ := exists_mem_ne (he b) x.val
  refine ⟨⟨b,⟨y,hy⟩⟩,rfl,?_⟩
  intro h
  exact hne (congrArg (colorOf (e:=e)) h.symm)

theorem fullEdge {e : B → Finset C} (he : ∀ b, 1 < (e b).card) (s : Set C) :
    (∃ i : Inc e, ∀ j : Inc e, j.fst = i.fst → colorOf j ∈ s)
      ↔ ∃ b, ↑(e b) ⊆ s := by
  constructor
  · rintro ⟨⟨b,x⟩,h⟩
    exact ⟨b,fun y hy => h ⟨b,⟨y,hy⟩⟩ rfl⟩
  · rintro ⟨b,h⟩
    obtain ⟨x,hx⟩ := card_pos.mp (lt_trans zero_lt_one (he b))
    refine ⟨⟨b,⟨x,hx⟩⟩,?_⟩
    rintro ⟨a,y⟩ rfl
    exact h y.property

end
end FiniteHodge
