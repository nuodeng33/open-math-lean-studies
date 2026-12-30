import IsoInvariantSpread
import IsoPairs
import Mathlib.Logic.Equiv.Fintype

namespace IsoInvariant

open Finset Iso
open scoped Classical

variable {K I : Type*} [Field K]

def Mate (w : I → Label) (i j : I) : Prop :=
  (w i = none ∧ i = j) ∨ (w i ≠ none ∧ w i = w j ∧ i ≠ j)

theorem Mate.symm {w : I → Label} {i j : I} (h : Mate w i j) : Mate w j i := by
  rcases h with ⟨h, rfl⟩ | ⟨h, e, ne⟩
  · exact .inl ⟨h, rfl⟩
  exact .inr ⟨e ▸ h, e.symm, ne.symm⟩

variable [Fintype I]

theorem paired_mate {w : I → Label} (h : Paired w) (i : I) : ∃! j, Mate w i j := by
  cases e : w i with
  | none =>
    refine ⟨i, .inl ⟨e, rfl⟩, ?_⟩
    rintro j (⟨_, rfl⟩ | ⟨hn, _⟩)
    · rfl
    exact (hn e).elim
  | some a =>
    have hi : i ∈ fiber w a := mem_fiber.mpr e
    obtain ⟨x, y, hxy, hf⟩ := card_eq_two.mp (h a ⟨i, hi⟩)
    have hu : ∃ j, i ≠ j ∧ fiber w a = {i, j} := by
      rw [hf] at hi
      rcases mem_insert.mp hi with hix | hiy
      · subst x
        exact ⟨y, hxy, hf⟩
      have hiy' := mem_singleton.mp hiy
      subst y
      exact ⟨x, hxy.symm, hf.trans (pair_comm _ _)⟩
    obtain ⟨j, hij, hj⟩ := hu
    have ej : j ∈ fiber w a := by rw [hj]; simp
    refine ⟨j, .inr ⟨by simp [e], e.trans (mem_fiber.mp ej).symm, hij⟩, ?_⟩
    rintro k (⟨hn, _⟩ | ⟨_, hik, hne⟩)
    · simp [e] at hn
    have hk : k ∈ fiber w a := mem_fiber.mpr (hik.symm.trans e)
    rw [hj] at hk
    exact mem_singleton.mp ((mem_insert.mp hk).resolve_left hne.symm)

theorem paired_matching {w : I → Label} (h : Paired w) :
    ∃ σ : Matching I, ∀ i j, Mate w i j ↔ j = σ.val i := by
  choose f hf hu using fun i =>
    (show ∃ j, Mate w i j ∧ ∀ k, Mate w i k → k = j from paired_mate h i)
  have hi : Function.Involutive f := fun i => hu (f i) i (hf i).symm |>.symm
  exact ⟨⟨f, hi⟩, fun i j => ⟨hu i j, by intro he; subst j; exact hf i⟩⟩

variable [LinearOrder I]

omit [Fintype I] in
def probe (e : I ↪ Axis) (σ : Matching I) (i : I) : Label :=
  if i = σ.val i then none else some (e (min i (σ.val i)))

omit [Fintype I] in
@[simp] theorem probe_none (e : I ↪ Axis) (σ : Matching I) (i : I) :
    probe e σ i = none ↔ i = σ.val i := by simp [probe]

omit [Fintype I] in
@[simp] theorem probe_twice (e : I ↪ Axis) (σ : Matching I) (i : I) :
    probe e σ (σ.val i) = probe e σ i := by
  simp only [probe, twice, min_comm (σ.val i) i, eq_comm (a := σ.val i) (b := i)]

theorem paired_probe {w : I → Label} (h : Paired w) (e : I ↪ Axis) :
    ∃ (σ : Matching I) (π : Equiv.Perm Axis), recolor π w = probe e σ := by
  obtain ⟨σ, hσ⟩ := paired_matching h
  have hw (i : I) : w i = w (σ.val i) := by
    rcases (hσ i _).2 rfl with ⟨_, hi⟩ | ⟨_, hi, _⟩
    · exact congrArg w hi
    exact hi
  have hex : ∀ i : ↥(edges σ), ∃ a : Axis, w i.val = some a := by
    intro i
    cases hi : w i.val with
    | none =>
      have hfi := (hσ i.val i.val).1 (.inl ⟨hi, rfl⟩)
      exact ((mem_edges.mp i.property).ne hfi).elim
    | some a => exact ⟨a, rfl⟩
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hneq : i.val ≠ j.val := fun h' => hne (Subtype.ext h')
    have hj := (hσ i.val j.val).1 (.inr ⟨by simp [hf i],
      (hf i).trans ((congrArg some hij).trans (hf j).symm), hneq⟩)
    have hj' := mem_edges.mp j.property
    rw [hj, twice] at hj'
    exact (mem_edges.mp i.property).not_ge hj'.le
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f (fun i => e i.val)
    hfi (e.injective.comp Subtype.val_injective)
  have hleft (i : I) (hi : i < σ.val i) : recolor π w i = probe e σ i := by
    let j : ↥(edges σ) := ⟨i, mem_edges.mpr hi⟩
    have hh : w i = some (f j) := hf j
    rw [recolor, hh, Option.map_some, hπ, probe, ite_eq_right hi.ne, min_eq_left hi.le]
  refine ⟨σ, π, ?_⟩
  funext i
  rcases lt_trichotomy i (σ.val i) with hi | hi | hi
  · exact hleft i hi
  · have hgap := (hσ i i).2 hi
    have hn : w i = none := hgap.elim And.left fun he => (he.2.2 rfl).elim
    rw [recolor, hn, Option.map_none, probe, ite_eq_left hi]
  have ht := hleft (σ.val i) (by simpa using hi)
  rw [probe_twice, recolor, ← hw] at ht
  exact ht

theorem probe_zero [CharZero K] {F : Form K I} (h : SOFixed F)
    (hc : Fintype.card I ≤ 20) (e : I ↪ Axis)
    (hz : ∀ σ : Matching I, coeff F (probe e σ) = 0) : F = 0 := by
  by_contra hn
  obtain ⟨w, hw, hne⟩ := exists_paired h hc hn
  obtain ⟨σ, π, hπ⟩ := paired_probe hw e
  apply hne
  rw [← perm_coeff h hc w π, hπ, hz]

end IsoInvariant
