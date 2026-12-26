module

public import RankCompetition.TR05.FanClose

/-!
Several input sites may share a codeword. A set of at most two
protected coordinates distinguishes each of them from its siblings.
Reuse these coordinates in its private intermediate site.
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

abbrev Words (I A B : Type) := I ⊕ A ⊕ (B × Bool)

structure Tile (a : Words I A B → Cell n S) where
  code : Code a
  owner : A → I
  tip : A → Cell n S
  lock : A → Finset S
  size : ∀ i, (lock i).card ≤ 2
  close : ∀ i, Close (tip i) (a (.inl (owner i)))
  off : ∀ i, tip i ≠ a (.inl (owner i))
  unique : ∀ i j, owner j = owner i → (∀ k ∈ lock i, tip j k = tip i k) → j = i

namespace Tile
variable {a : Words I A B → Cell n S} (T : Tile a)

def aux (i : A) : Cell n S :=
  fun j => if j ∈ T.lock i then T.tip i j else a (.inr (.inl i)) j

def idx : Sites A B → Words I A B := Sum.map T.owner id

def pos : Sites A B → Cell n S := Sum.elim T.tip
  (Sum.elim T.aux (fun b => a (.inr (.inr b))))

theorem located (i : Sites A B) : Close (T.pos i) (a (T.idx i)) := by
  rcases i with i|i|b
  · exact T.close i
  · refine ⟨T.lock i,T.size i,fun j hj => ?_⟩
    exact ite_eq_right hj
  exact Close.refl _

theorem right_eq (u : Sites A B) (v : A ⊕ (B × Bool))
    (h : T.idx u = .inr v) : u = .inr v := by
  cases u with
  | inl x => simp [idx] at h
  | inr x => exact congrArg Sum.inr (Sum.inr.inj h)

theorem left_eq (u : Sites A B) (i : A) (h : T.idx u = .inl (T.owner i))
    (he : ∀ k ∈ T.lock i, T.pos u k = T.tip i k) : u = .inl i := by
  cases u with
  | inr v => simp [idx] at h
  | inl j => exact congrArg Sum.inl (T.unique i j (Sum.inl.inj h) he)

theorem injective : Function.Injective T.pos := by
  intro i j h
  have he := T.code.agrees (T.located i) (h.symm ▸ T.located j : Close (T.pos i) (a (T.idx j)))
  cases j with
  | inr v => exact T.right_eq _ v he
  | inl k => exact T.left_eq _ k he (fun l _ => congrFun h l)

theorem box_in (u v w : Sites A B) (h : Box (T.pos u) (T.pos v) (T.pos w)) :
    T.idx w = T.idx u ∨ T.idx w = T.idx v :=
  T.code.away (T.located w) (T.located u) (T.located v) h

theorem nearby (i : A) : Alone T.pos (.inl i) (via i) := by
  intro w h
  rcases T.box_in _ _ _ h with h₁|h₂
  · left
    apply T.left_eq _ i h₁
    intro k hk
    rcases h k with he|he
    · exact he
    exact he.trans (ite_eq_left hk)
  exact .inr (T.right_eq _ _ h₂)

theorem distant (i j : A ⊕ (B × Bool)) : Alone T.pos (.inr i) (.inr j) :=
  fun _ h => (T.box_in _ _ _ h).imp (T.right_eq _ i) (T.right_eq _ j)

def net : Net n S A B where
  atSite := T.pos
  inj := T.injective
  near := T.nearby
  far i b := T.distant (.inl i) (.inr b)
  ends b := T.distant (.inr (b,true)) (.inr (b,false))

end Tile

end RankCompetition.TR05.Fan
