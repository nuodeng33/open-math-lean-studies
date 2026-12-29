module

public import LogRank.NestedStop

/-! Add singleton labels to a common pair of set systems at every prescribed rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

/-- A list of opposite set labels. It has a sparse 1-intersection rule
and every disjoint rectangle hits few of its paired 0-entries. -/
def incidence (L B : Z → Set (Fin p)) (x y : Z) :=
  decide (∃ i, i ∈ L x ∧ i ∈ B y)

structure Source (Z : Type) [Fintype Z] (p a : ℕ) where
  L : Z → Set (Fin p)
  B : Z → Set (Fin p)
  one : Unique (incidence L B) L B
  rare : Rare (incidence L B) (price a)

def extra (hr : p ≤ r) (S : Set (Fin p)) : Set (Fin r) := (Fin.castLEEmb hr) '' S

theorem extra_iff (hr : p ≤ r) (S T : Set (Fin p)) :
    (∃ i, i ∈ extra hr S ∧ i ∈ extra hr T) ↔ ∃ j, j ∈ S ∧ j ∈ T := by
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,j,hj,he⟩
    exact ⟨i,hi,(Fin.castLEEmb hr).injective he ▸ hj⟩
  rintro ⟨i,hi,hj⟩
  exact ⟨_,⟨i,hi,rfl⟩,i,hj,rfl⟩

def labels (hr : p ≤ r) (L : Z → Set (Fin p)) : Fin r ⊕ Z → Set (Fin r) :=
  Sum.elim (fun i => {i}) (fun z => extra hr (L z))

variable [Fintype Z] (P : Source Z p a) (hr : p ≤ r)

def big := incidence (labels hr P.L) (labels hr P.B)

theorem old (x y : Z) :
    big P hr (.inr x) (.inr y) = incidence P.L P.B x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [big,incidence,decide_eq_true_iff]
  exact extra_iff _ _ _

theorem singles (i j : Fin r) :
    big P hr (.inl i) (.inl j) = decide (i = j) := by
  simp [big,incidence,labels]

theorem unique : Unique (big P hr) (labels hr P.L) (labels hr P.B) := by
  refine ⟨fun _ _ => decide_eq_true_iff,?_⟩
  intro x y i j h₁ h₂ h₃ h₄
  cases x with
  | inl t =>
    exact (show i = t from h₁).trans (show j = t from h₃).symm
  | inr x =>
    cases y with
    | inl t => exact (show i = t from h₂).trans (show j = t from h₄).symm
    | inr y =>
      obtain ⟨i,hi,rfl⟩ := h₁
      obtain ⟨j,hj,rfl⟩ := h₃
      obtain ⟨i',hi',he⟩ := h₂
      obtain ⟨j',hj',hg⟩ := h₄
      have h := P.one.atMost x y i j hi ((Fin.castLEEmb hr).injective he ▸ hi')
        hj ((Fin.castLEEmb hr).injective hg ▸ hj')
      exact congrArg _ h

def sample (w : Fin m → Z) :=
  table (big P hr) Sum.inl Sum.inl Sum.inr Sum.inr w

theorem scarce [Nonempty Z] {W : Words Z m} (q : Shape a p n r m)
    (hW : Fintype.card Z^m ≤ 2^(3*a+5+a*m)*W.card)
    (hu : ∀ w ∈ W, Computes (sample P q.low w) n) : False := by
  apply stop (l := Sum.inr) (e := Sum.inr) (singles P q.low) (unique P q.low).width _ q hW hu
  simpa only [old] using P.rare

end LogRank.Nested
