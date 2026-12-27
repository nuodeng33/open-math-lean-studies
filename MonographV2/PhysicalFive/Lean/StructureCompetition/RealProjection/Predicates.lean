module

public import StructureCompetition.RealProjection.Functions

/-! Semialgebraic predicates as Boolean functions of finitely many polynomial signs. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

def Semi (P : E → Prop) := ∃ S : Finset (PolyRing E),
  ∀ x y, Agrees S (point x) (point y) → (P x ↔ P y)

namespace Semi

variable {P Q : E → Prop}

theorem const (p : Prop) : Semi (fun _ : E => p) :=
  ⟨∅,fun _ _ _ => Iff.rfl⟩

theorem congr (h : Semi P) (he : ∀ x, P x ↔ Q x) : Semi Q :=
  (funext fun x => propext (he x)) ▸ h

theorem neg (h : Semi P) : Semi (fun x => ¬P x) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun _ _ hh => not_congr (hS _ _ hh)⟩

theorem and (h : Semi P) (g : Semi Q) : Semi (fun x => P x ∧ Q x) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := g
  exact ⟨S ∪ T,fun _ _ hh => and_congr (hS _ _ (hh.mono Finset.subset_union_left))
    (hT _ _ (hh.mono Finset.subset_union_right))⟩

theorem or (h : Semi P) (g : Semi Q) : Semi (fun x => P x ∨ Q x) :=
  (h.neg.and g.neg).neg.congr (by intro; tauto)

theorem imp (h : Semi P) (g : Semi Q) : Semi (fun x => P x → Q x) :=
  (h.neg.or g).congr (by intro; tauto)

theorem iff (h : Semi P) (g : Semi Q) : Semi (fun x => P x ↔ Q x) :=
  ((h.imp g).and (g.imp h)).congr (by intro; tauto)

theorem all_finset {ι : Type*} (s : Finset ι) {p : ι → E → Prop} (h : ∀ i ∈ s, Semi (p i)) :
    Semi (fun x => ∀ i ∈ s, p i x) := by
  induction s using Finset.induction with
  | empty => simpa using const (E := E) True
  | @insert b s hb ih =>
    simp only [Finset.forall_mem_insert] at *
    exact h.1.and (ih h.2)

theorem all_finite {ι : Type*} [Finite ι] {p : ι → E → Prop} (h : ∀ i, Semi (p i)) :
    Semi (fun x => ∀ i, p i x) := by
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ,forall_const] using
    all_finset (p := p) Finset.univ (fun i _ => h i)

theorem some_finite {ι : Type*} [Finite ι] {p : ι → E → Prop} (h : ∀ i, Semi (p i)) :
    Semi (fun x => ∃ i, p i x) :=
  (all_finite (p := fun i x => ¬ p i x) (fun i => (h i).neg)).neg.congr (by simp)

theorem preimage {P : F → Prop} {g : E → F} (h : Semi P) (hg : PMap g) :
    Semi (fun x => P (g x)) := by
  let pull : PolyRing F → PolyRing E := fun f => ⟨fun x => f.val (g x),IsPoly.comp f.property hg⟩
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image pull,fun x y he => hS _ _ ?_⟩
  exact fun f hf => he _ (Finset.mem_image_of_mem pull hf)

end Semi

namespace IsPoly

variable {f g : E → ℝ}

lemma positive (h : IsPoly f) : Semi (fun x => 0 < f x) :=
  ⟨{⟨f,h⟩},fun _ _ he => (he _ (Finset.mem_singleton_self _)).1⟩

lemma zero (h : IsPoly f) : Semi (fun x => f x = 0) :=
  ⟨{⟨f,h⟩},fun _ _ he => (he _ (Finset.mem_singleton_self _)).zero⟩

lemma lt (h : IsPoly f) (hg : IsPoly g) : Semi (fun x => f x < g x) :=
  (hg.sub h).positive.congr (fun _ => sub_pos)

lemma le (h : IsPoly f) (hg : IsPoly g) : Semi (fun x => f x ≤ g x) :=
  (hg.lt h).neg.congr (fun _ => not_lt)

lemma eq (h : IsPoly f) (hg : IsPoly g) : Semi (fun x => f x = g x) :=
  (h.sub hg).zero.congr (fun _ => sub_eq_zero)

end IsPoly

end

end StructureCompetition.RealProjection
