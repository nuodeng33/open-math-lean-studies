module

public import RankCompetition.NR01.TransferTenCost

/-! Finite graph on active five-element sets. A function is
locally constant when it agrees at neighboring sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

abbrev Atom := Finset (Fin 9)

def Adj (X Y : Atom) : Prop := (X ∩ Y).card = 4

def near (A : NineSets) (X : Atom) := A.filter (Adj X)

def Flat (A : NineSets) (g : Atom → ℤ) :=
  ∀ X ∈ A, ∀ Y ∈ A, Adj X Y → g X = g Y

def Connected (A : NineSets) := ∀ g, Flat A g → ∀ X ∈ A, ∀ Y ∈ A, g X = g Y

def Together (A : NineSets) := ∀ T : Atom, Connected (hits A T)

def Simple (A : NineSets) :=
  Complete A ∧ ∀ T : Atom, T.card = 4 → (hits A T).card ≤ 2

def Sparse (A : NineSets) :=
  ∀ B ⊆ A, B.Nonempty → ∃ X ∈ B, (near B X).card ≤ 2

def Tip (A : NineSets) (X : Atom) : Prop :=
  X ∈ A ∧ (near A X).card ≤ 2 ∧ Connected (A.erase X)

variable {A B : NineSets} {X Y Z T : Atom}

lemma Adj.symm (h : Adj X Y) : Adj Y X := by rwa [Adj,inter_comm]

lemma Adj.ne (h : Adj X Y) (hc : X.card = 5) : X ≠ Y := by
  rintro rfl
  rw [Adj,inter_self,hc] at h
  contradiction

@[simp] lemma mem_near : Y ∈ near A X ↔ Y ∈ A ∧ Adj X Y := mem_filter

lemma near_le (hs : A ⊆ B) (X : Atom) : near A X ⊆ near B X := by
  intro Y h
  exact mem_near.mpr ⟨hs (mem_near.mp h).1,(mem_near.mp h).2⟩

lemma Flat.sub {g : Atom → ℤ} (hg : Flat A g) (hs : B ⊆ A) : Flat B g :=
  fun X hX Y hY => hg X (hs hX) Y (hs hY)

lemma Together.connected (h : Together A) : Connected A := by
  have he : hits A ∅ = A := by ext; simp
  exact he ▸ h ∅

lemma Simple.sub (h : Simple A) (hs : B ⊆ A) : Simple B :=
  ⟨fun _ hX => h.1 _ (hs hX),fun T ht => (card_le_card (hits_mono hs T)).trans (h.2 _ ht)⟩

lemma Sparse.sub (h : Sparse A) (hs : B ⊆ A) : Sparse B := fun _ hB => h _ (hB.trans hs)

lemma Simple.unique (h : Simple A) (ht : T.card = 4)
    (hx : X ∈ A) (hy : Y ∈ A) (hz : Z ∈ A)
    (tx : T ⊆ X) (ty : T ⊆ Y) (tz : T ⊆ Z) (hxy : X ≠ Y) (hxz : X ≠ Z) :
    Y = Z := by
  have hs : {X,Y,Z} ⊆ hits A T := insert_subset (mem_hits.mpr ⟨hx,tx⟩)
    (insert_subset (mem_hits.mpr ⟨hy,ty⟩) (singleton_subset_iff.mpr (mem_hits.mpr ⟨hz,tz⟩)))
  have hl := (card_le_card hs).trans (h.2 T ht)
  by_contra hne
  rw [card_insert_of_notMem (by simp [hxy,hxz]),card_insert_of_notMem (by simp [hne]),
    card_singleton] at hl
  omega

lemma choose_value {B : NineSets} (v : Atom → ℤ)
    (h : ∀ Y ∈ B, ∀ Z ∈ B, v Y = v Z) :
    ∃ t : ℤ, ∀ Y ∈ B, v Y = t := by
  rcases B.eq_empty_or_nonempty with he|⟨Z,hz⟩
  · exact ⟨0,by simp [he]⟩
  exact ⟨v Z,fun Y hy => h Y hy Z hz⟩

def replace (X : Atom) (t : ℤ) (g : Atom → ℤ) (Y : Atom) := if Y = X then t else g Y

@[simp] lemma replace_self (X : Atom) (t : ℤ) (g : Atom → ℤ) : replace X t g X = t := by
  simp [replace]

lemma replace_of_ne (h : Y ≠ X) (t : ℤ) (g : Atom → ℤ) : replace X t g Y = g Y := by
  simp [replace,h]

lemma connected_erase (h : Connected A)
    (hh : ∀ g, Flat (A.erase X) g → ∀ Y ∈ near (A.erase X) X,
      ∀ Z ∈ near (A.erase X) X, g Y = g Z) :
    Connected (A.erase X) := by
  intro g hg Y hy Z hz
  obtain ⟨t,ht⟩ := choose_value g (hh _ hg)
  have he : Flat A (replace X t g) := by
    intro U hu V hv huv
    by_cases he : U = X
    · subst U
      rw [replace_self]
      by_cases he' : V = X
      · rw [he',replace_self]
      rw [replace_of_ne he']
      exact (ht V (mem_near.mpr ⟨mem_erase.mpr ⟨he',hv⟩,huv⟩)).symm
    rw [replace_of_ne he]
    by_cases he' : V = X
    · subst V
      rw [replace_self]
      exact ht U (mem_near.mpr ⟨mem_erase.mpr ⟨he,hu⟩,huv.symm⟩)
    rw [replace_of_ne he']
    exact hg U (mem_erase.mpr ⟨he,hu⟩) V (mem_erase.mpr ⟨he',hv⟩) huv
  have e := h _ he Y (mem_erase.mp hy).2 Z (mem_erase.mp hz).2
  rwa [replace_of_ne (mem_erase.mp hy).1,replace_of_ne (mem_erase.mp hz).1] at e

end RankCompetition.NR01.Odd.Ten.Peel
