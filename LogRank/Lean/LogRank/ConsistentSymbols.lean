module

public import LogRank.CubeDictator

/-! All public lookup functions are available on the row side.
If locally consistent symbols form an actual column, the only
Boolean functions preserving row sums are constants, columns
and their complements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}
variable {u : X → Bool} {c : Bool}

variable {I Q : Type} {a : I → Y → Q}

abbrev Input (I Q : Type) := I × (Q → Bool)

def readAt (a : I → Y → Q) (x : Input I Q) (y : Y) := x.2 (a x.1 y)

def CompatibleWith (a : I → Y → Q) (p : I → Q) :=
  ∀ i j (D E : Q → Bool), (∀ y, D (a i y) = E (a j y)) → D (p i) = E (p j)

def Glue (a : I → Y → Q) :=
  ∀ p : I → Q, CompatibleWith a p → ∃ y, ∀ i, p i = a i y

def Simple (f : X → Y → Bool) (u : X → Bool) :=
  (∃ b, ∀ x, u x = b) ∨ (∃ j, ∃ e : Bool → Bool, ∀ x, u x = e (f x j))

variable {W : Input I Q → Bool}

theorem slice (hu : Preserves (readAt a) W) (i : I) :
    LocalLaw (fun D => W (i,D)) :=
  fun _ _ _ _ h => hu _ _ _ _ (fun j => h (a i j))

theorem ends (hu : Preserves (readAt a) W) (i j : I) (t : Bool) :
    W (i,flatWord Q t) = W (j,flatWord Q t) := hu.row rfl

theorem represent [Fintype Q] (ha : Glue a) (hu : Preserves (readAt a) W) :
    Simple (readAt a) W := by
  cases isEmpty_or_nonempty I with
  | inl h => exact Or.inl ⟨true,fun x => isEmptyElim x.1⟩
  | inr h =>
    obtain ⟨o⟩ := h
    let e := fun t => W (o,flatWord Q t)
    by_cases he : e false = e true
    · refine Or.inl ⟨e false,fun x => ?_⟩
      have h₀ : W (x.1,flatWord Q false) = W (x.1,flatWord Q true) :=
        (ends hu _ o false).trans (he.trans (ends hu o _ true))
      exact (constant_law (slice hu x.1) h₀ x.2).trans (ends hu _ _ _)
    have hi : Function.Injective e := by
      intro x y hh
      cases x <;> cases y <;> first | rfl | contradiction | exact False.elim (he hh.symm)
    have hn (i : I) : W (i,flatWord Q false) ≠ W (i,flatWord Q true) :=
      fun h => he ((ends hu o _ false).trans (h.trans (ends hu _ o true)))
    choose p hp using fun i => local_pin (slice hu i) (hn i)
    have ht (i) (D : Q → Bool) : W (i,D) = e (D (p i)) :=
      (hp i D).trans (ends hu i o _)
    have hc : CompatibleWith a p := by
      intro i j D E h
      apply hi
      exact (ht _ _).symm.trans ((hu.row (x := (i,D)) (y := (j,E)) (funext h)).trans (ht _ _))
    obtain ⟨y,hy⟩ := ha p hc
    exact Or.inr ⟨y,e,fun x => (ht x.1 x.2).trans (congrArg (fun t => e (x.2 t)) (hy x.1))⟩

end LogRank.Literals
