module

public import RankCompetition.NR01.TransferArcPosition
public import RankCompetition.NR01.TransferArcForest

/-! On a family without leaves, every cut of the circular
diagram satisfies the ordered path conditions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n : ℕ}

def ends (p : Cell n) : Finset ℕ := {2*p.1.val+1,2*p.2.val}

def sites (T : Finset (Cell n)) := T.biUnion ends

def Core (T : Finset (Cell n)) := ∀ p ∈ T, ∀ a ∈ ends p, ∃ q ∈ T, q ≠ p ∧ a ∈ ends q

lemma at_site (t x : ℕ) (p : Cell n) :
    (first t p = x ∨ last t p = x) ↔ ∃ a ∈ ends p, shift n t a = x := by
  rw [endpoint]
  simp [ends,row,col]

variable {T : Finset (Cell n)} {t x y : ℕ} {p : Cell n}

lemma through (hp : p ∈ T) (hx : first t p = x ∨ last t p = x) :
    ∃ y, Adjacent (arrows T t) x y ∧
      ((first t p = x ∧ last t p = y) ∨ (first t p = y ∧ last t p = x)) := by
  rcases hx with h|h
  · exact ⟨_,Or.inl ⟨p,hp,h,rfl⟩,Or.inl ⟨h,rfl⟩⟩
  exact ⟨_,Or.inr ⟨p,hp,rfl,h⟩,Or.inr ⟨rfl,h⟩⟩

lemma Core.two (h : Core T) (ht : t < 2*n)
    (hs : ∀ p ∈ T, first t p < last t p) (hx : Active (arrows T t) x) :
    ∃ a b, Adjacent (arrows T t) x a ∧ Adjacent (arrows T t) x b ∧ a ≠ b := by
  have he : ∃ p ∈ T, first t p = x ∨ last t p = x := by
    obtain ⟨y,hy⟩ := hx
    rcases hy with ⟨p,hp,hx,_⟩|⟨p,hp,_,hx⟩
    · exact ⟨p,hp,Or.inl hx⟩
    exact ⟨p,hp,Or.inr hx⟩
  obtain ⟨p,hp,hx⟩ := he
  obtain ⟨a,ha,ha'⟩ := (at_site _ _ _).mp hx
  obtain ⟨q,hq,hne,hq'⟩ := h _ hp _ ha
  obtain ⟨b,hb,hb'⟩ := through hp hx
  obtain ⟨c,hc,hc'⟩ := through (t := t) (x := x) hq ((at_site _ _ _).mpr ⟨_,hq',ha'⟩)
  refine ⟨b,c,hb,hc,?_⟩
  intro hbc
  have h₁ := hs _ hp
  have h₂ := hs _ hq
  exact hne (unique_ends ht (by omega) (by omega))

variable {u v : Fin n → ℝ}

theorem Core.ordered (h : Core T) (ht : t < 2*n) (hn : 3 ≤ n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : ∀ i j, u i*v j ≤ slack n i j)
    (hT : T ⊆ tight u v) : Ordered (arrows T t) := by
  have hh (p) (hp : p ∈ T) :=
    gap_size hn ht (mem_filter.mp (hT hp)).2.1
  refine ⟨?_,?_,?_,fun _ => h.two ht fun p hp => by have := (hh p hp).1;omega⟩
  · rintro _ _ ⟨p,hp,rfl,rfl⟩
    have := (hh p hp).1
    omega
  · rintro _ _ ⟨p,hp,rfl,rfl⟩
    exact (hh p hp).2.2
  rintro _ _ _ _ ⟨p,hp,rfl,rfl⟩ ⟨q,hq,rfl,rfl⟩
  exact shift_nest ht (bounds p).2 (bounds p).1 (bounds q).2 (bounds q).1
    (noncross hn hu hv hs (hT hp) (hT hq)) (noncross hn hu hv hs (hT hq) (hT hp))

end RankCompetition.NR01.Transfer.Arc
