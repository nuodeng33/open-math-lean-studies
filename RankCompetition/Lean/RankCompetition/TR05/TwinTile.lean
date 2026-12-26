module

public import RankCompetition.TR05.TwinHub

/-!
Pair the available matrix units. Two different units in the same
row or column are precisely a value and an independent tangent
direction on a ruling of the matrix Segre.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

structure Tile (I : Type) (S : Finset (A × B)) where
  atCell : I → Bool → A × B
  mem : ∀ i b, atCell i b ∈ S
  touch : ∀ i, Touch (atCell i false) (atCell i true)
  sep : ∀ i j a b, atCell i a = atCell j b → i = j ∧ a = b

variable {l : ℕ} {S : Finset (A × B)} {z : B}

theorem Hub.tiles (h : Hub S z) (hc : 2*l ≤ S.card) : Nonempty (Tile (Fin l) S) := by
  induction l generalizing S with
  | zero =>
    exact ⟨⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ l ih =>
    obtain ⟨p,hp,q,hq,hne,ht,hr⟩ := h.take (by omega)
    have hq' := mem_erase.mpr ⟨hne.symm,hq⟩
    have h₀ : 2*l ≤ ((S.erase p).erase q).card := by
      rw [card_erase_of_mem hq',card_erase_of_mem hp];omega
    obtain ⟨e⟩ := ih hr h₀
    let f : Bool → A × B := fun b => if b then q else p
    have hdiff (i : Fin l) (a b) : f a ≠ e.atCell i b := by
      have hj := mem_erase.mp (e.mem i b)
      cases a
      · exact Ne.symm (mem_erase.mp hj.2).1
      exact Ne.symm hj.1
    refine ⟨⟨Fin.cons f e.atCell,?_,?_,?_⟩⟩
    · intro i b
      cases i using Fin.cases with
      | zero => cases b;exact hp;exact hq
      | succ i => exact (mem_erase.mp (mem_erase.mp (e.mem i b)).2).2
    · intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => exact e.touch i
    intro i j a b he
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        refine ⟨rfl,?_⟩
        change f a = f b at he
        cases a <;> cases b
        · rfl
        · exact (hne he).elim
        · exact (hne he.symm).elim
        rfl
      | succ j => exact (hdiff j a b he).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hdiff i b a he.symm).elim
      | succ j =>
        have ht' := e.sep i j a b he
        exact ⟨congrArg Fin.succ ht'.1,ht'.2⟩

theorem Hub.tile [Fintype I] (h : Hub S z) (hc : 2*Fintype.card I ≤ S.card) :
    Nonempty (Tile I S) := by
  obtain ⟨e⟩ := h.tiles hc
  let f := Fintype.equivFin I
  refine ⟨⟨fun i => e.atCell (f i), fun i => e.mem (f i), fun i => e.touch (f i),?_⟩⟩
  intro i j a b he
  obtain ⟨hij,hab⟩ := e.sep _ _ _ _ he
  exact ⟨f.injective hij,hab⟩

end RankCompetition.TR05.Twin
