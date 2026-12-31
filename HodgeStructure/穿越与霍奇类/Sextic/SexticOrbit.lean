import SexticCells
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Fintype.OfMap

namespace Sextic

variable {Y A B C : Type*} {p : Y → A} {q : Y → B} {r : Y → C}

theorem sameCell (m : Mobile p q r) (surj : Function.Surjective p) (a u : A) :
    Nonempty (Cell p a ≃ Cell p u) := by
  obtain ⟨x,hx⟩ := surj a
  obtain ⟨y,hy⟩ := surj u
  obtain ⟨e,he,hp,_,_⟩ := m x y
  refine ⟨Equiv.subtypeEquiv e ?_⟩
  intro z
  change p z = a ↔ p (e z) = u
  rw [← hx,← hy,← he]
  exact hp z x

theorem rectangular [Fintype Y] [Fintype A] [DecidableEq A]
    (m : Mobile p q r) (surj : Function.Surjective p) (a : A) :
    Fintype.card Y = Fintype.card A * width p a := by
  let f : ∀ u : A, Cell p u ≃ Cell p a := fun u => Classical.choice (sameCell m surj u a)
  let m₁ := (Equiv.sigmaFiberEquiv p).symm
  let m₂ := Equiv.sigmaCongrRight (β₁ := Cell p) (β₂ := fun _ => Cell p a) f
  let m₃ := Equiv.sigmaEquivProd A (Cell p a)
  simpa only [Fintype.card_prod] using (Fintype.card_congr ((m₁.trans m₂).trans m₃))

section Orbit

variable (G : Type*) [Group G] [MulAction G A] [MulAction G B] [MulAction G C]
variable (v : A × B × C)

abbrev Rows := ↥(MulAction.orbit G v)
abbrev first (y : Rows G v) := y.val.1
abbrev second (y : Rows G v) := y.val.2.1
abbrev third (y : Rows G v) := y.val.2.2

def row (g : G) : Rows G v := ⟨g⁻¹ • v,MulAction.mem_orbit v g⁻¹⟩

theorem reachable : Function.Surjective (row G v) := by
  rintro ⟨u,hu⟩
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hu
  exact ⟨g⁻¹,Subtype.ext (congrArg (fun t : G => t • v) (inv_inv g))⟩

noncomputable abbrev finiteRows [Fintype G] : Fintype (Rows G v) := by
  classical
  exact Fintype.ofSurjective _ (reachable G v)

theorem orbitMobile : Mobile (first G v) (second G v) (third G v) := by
  intro x y
  obtain ⟨g,eg⟩ := MulAction.exists_smul_eq G x y
  refine ⟨MulAction.toPerm g,eg,?_,?_,?_⟩
  · intro i j
    change i.val.1 = j.val.1 ↔ g • i.val.1 = g • j.val.1
    exact ⟨congrArg (fun z => g • z),smul_left_cancel g⟩
  · intro i j
    change i.val.2.1 = j.val.2.1 ↔ g • i.val.2.1 = g • j.val.2.1
    exact ⟨congrArg (fun z => g • z),smul_left_cancel g⟩
  · intro i j
    change i.val.2.2 = j.val.2.2 ↔ g • i.val.2.2 = g • j.val.2.2
    exact ⟨congrArg (fun z => g • z),smul_left_cancel g⟩

theorem orbitJoint : Joint (first G v) (second G v) (third G v) :=
  fun _ _ i j k => Subtype.ext (Prod.ext i (Prod.ext j k))

variable (a : A) (b : B) (c : C)

theorem readRow (g : G) :
    (g • a = v.1 ↔ first G v (row G v g) = a) ∧
    (g • b = v.2.1 ↔ second G v (row G v g) = b) ∧
    (g • c = v.2.2 ↔ third G v (row G v g) = c) :=
  ⟨(smul_eq_iff_eq_inv_smul g).trans eq_comm,
    (smul_eq_iff_eq_inv_smul g).trans eq_comm,
    (smul_eq_iff_eq_inv_smul g).trans eq_comm⟩

theorem orbitSplit (h : ∀ g : G, Exactly (g • a = v.1) (g • b = v.2.1) (g • c = v.2.2)) :
    Split (first G v) (second G v) (third G v) a b c := by
  intro y
  obtain ⟨g,rfl⟩ := reachable G v y
  obtain ⟨u,w,z⟩ := readRow G v a b c g
  rw [←u,←w,←z]
  exact h g

variable [MulAction.IsPretransitive G A] [MulAction.IsPretransitive G B]
    [MulAction.IsPretransitive G C]

theorem orbitFull : Function.Surjective (first G v) ∧ Function.Surjective (second G v) ∧
    Function.Surjective (third G v) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G v.1 x
    exact ⟨⟨g • v,MulAction.mem_orbit v g⟩,hg⟩
  · intro x
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G v.2.1 x
    exact ⟨⟨g • v,MulAction.mem_orbit v g⟩,hg⟩
  · intro x
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G v.2.2 x
    exact ⟨⟨g • v,MulAction.mem_orbit v g⟩,hg⟩

variable [Fintype A]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
variable [Fintype (Rows G v)]

theorem commonRows
    (h : ∀ g : G, Exactly (g • a = v.1) (g • b = v.2.1) (g • c = v.2.2)) :
    let t := Fintype.card (Rows G v)
    (t = 3 ∨ t = 4 ∨ t = 6) ∧
      (∀ x, width (first G v) x ≤ 2) ∧
      (∀ x, width (second G v) x ≤ 2) ∧
      (∀ x, width (third G v) x ≤ 2) ∧
      (t = 6 → Fintype.card A = 3 ∧ ∀ x, width (first G v) x = 2) := by
  have m := orbitMobile G v
  have j := orbitJoint G v
  have sp := orbitSplit G v a b c h
  obtain ⟨p₁,p₂,p₃⟩ := orbitFull G v
  obtain ⟨x,hx⟩ := p₁ a
  obtain ⟨y,hy⟩ := p₂ b
  obtain ⟨z,hz⟩ := p₃ c
  have e₁ : Nonempty (Cell (first G v) a) := ⟨x,hx⟩
  have e₂ : Nonempty (Cell (second G v) b) := ⟨y,hy⟩
  have e₃ : Nonempty (Cell (third G v) c) := ⟨z,hz⟩
  have t := patterns m j sp e₁ e₂ e₃
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · omega
  · intro l
    obtain ⟨e⟩ := sameCell m p₁ l a
    exact (Fintype.card_congr e).le.trans (two m j sp e₁ e₂ e₃)
  · intro l
    obtain ⟨e⟩ := sameCell m.rot p₂ l b
    exact (Fintype.card_congr e).le.trans (two m.rot j.rot sp.rot e₂ e₃ e₁)
  · intro l
    obtain ⟨e⟩ := sameCell m.rot.rot p₃ l c
    exact (Fintype.card_congr e).le.trans (two m.rot.rot j.rot.rot sp.rot.rot e₃ e₁ e₂)
  · intro six
    have twoWidth : width (first G v) a = 2 := by omega
    obtain eqn := rectangular m p₁ a
    rw [twoWidth,six] at eqn
    refine ⟨by omega,?_⟩
    intro l
    obtain ⟨e⟩ := sameCell m p₁ l a
    exact (Fintype.card_congr e).trans twoWidth
end Orbit

end Sextic
