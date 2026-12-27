module

public import RankCompetition.NR01.TransferTenTriple

/-! An antisymmetric edge labeling is a difference of vertex
values if this holds on every three-label star. We record
this as a property of the underlying family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

abbrev EdgeLabels := Atom → Atom → ℤ

def Skew (e : EdgeLabels) := ∀ X Y, e X Y = - e Y X

def Primitive (A : NineSets) (e : EdgeLabels) (f : Atom → ℤ) :=
  ∀ X ∈ A, ∀ Y ∈ A, Adj X Y → e X Y = f X - f Y

def ExactOn (A : NineSets) (e : EdgeLabels) := ∃ f, Primitive A e f

def Cycles (A : NineSets) :=
  ∀ e, Skew e → (∀ T : Atom, T.card = 3 → ExactOn (hits A T) e) → ExactOn A e

variable {A B : NineSets} {X Y Z T : Atom}

variable {e : EdgeLabels} {f g : Atom → ℤ}

lemma Primitive.sub (h : Primitive A e f) (hs : B ⊆ A) : Primitive B e f :=
  fun _ hx _ hy => h _ (hs hx) _ (hs hy)

lemma ExactOn.sub (h : ExactOn A e) (hs : B ⊆ A) : ExactOn B e :=
  ⟨_,h.choose_spec.sub hs⟩

lemma Primitive.offset (hf : Primitive A e f) (hg : Primitive A e g) :
    Flat A (fun x => f x - g x) := by
  intro x hx y hy hxy
  have h := (hf x hx y hy hxy).symm.trans (hg x hx y hy hxy)
  change f x - g x = f y - g y
  omega

lemma Primitive.insert (h : Primitive A e f) (he : Skew e) (hx : X ∉ A)
    (ha : ∀ Y ∈ near A X, ∀ Z ∈ near A X, e X Y + f Y = e X Z + f Z) :
    ExactOn (insert X A) e := by
  obtain ⟨t,ht⟩ := choose_value (fun Y => e X Y + f Y) ha
  have ne {Y} (hy : Y ∈ A) : Y ≠ X := fun eq => hx (eq ▸ hy)
  have hself : e X X = 0 := by have := he X X; omega
  refine ⟨replace X t f,?_⟩
  intro Y hy Z hz hyz
  rcases mem_insert.mp hy with rfl|hy'
  · rw [replace_self]
    rcases mem_insert.mp hz with rfl|hz
    · rw [replace_self,hself,sub_self]
    rw [replace_of_ne (ne hz)]
    have := ht Z (mem_near.mpr ⟨hz,hyz⟩)
    omega
  rw [replace_of_ne (ne hy')]
  rcases mem_insert.mp hz with rfl|hz
  · rw [replace_self,he]
    have := ht Y (mem_near.mpr ⟨hy',hyz.symm⟩)
    omega
  rw [replace_of_ne (ne hz)]
  exact h _ hy' _ hz hyz

lemma Cycles.adjoin (h : Cycles A) (ht : Together A) (hs : Simple (insert X A)) (hx : X ∉ A) :
    Cycles (insert X A) := by
  intro e he hT
  obtain ⟨f,hf⟩ := h e he fun T h₃ =>
    (hT T h₃).sub (hits_mono (subset_insert _ _) T)
  apply hf.insert he hx
  intro Y hy Z hz
  by_cases hyz : Y = Z
  · rw [hyz]
  have h₁ := (near_le (subset_insert X A) X) hy
  have h₂ := (near_le (subset_insert X A) X) hz
  let U := core X Y Z
  obtain ⟨g,hg⟩ := hT U (hs.three (mem_insert_self _ _) h₁ h₂ hyz)
  have h₃ := (ht U) _ ((hf.sub (show hits A U ⊆ A from filter_subset _ _)).offset
    (hg.sub (hits_mono (subset_insert _ _) _)))
  have hxU : X ∈ hits (insert X A) U := mem_hits.mpr ⟨mem_insert_self _ _,core_left _ _ _⟩
  have hyU : Y ∈ hits A U := mem_hits.mpr ⟨(mem_near.mp hy).1,core_middle _ _ _⟩
  have hzU : Z ∈ hits A U := mem_hits.mpr ⟨(mem_near.mp hz).1,core_right _ _ _⟩
  have hk : f Y - g Y = f Z - g Z := h₃ Y hyU Z hzU
  have hL := hg X hxU Y (hits_mono (subset_insert _ _) _ hyU) (mem_near.mp hy).2
  have hR := hg X hxU Z (hits_mono (subset_insert _ _) _ hzU) (mem_near.mp hz).2
  omega

end RankCompetition.NR01.Odd.Ten.Peel
