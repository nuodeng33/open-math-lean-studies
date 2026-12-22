module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Polynomial gates and free linear readout

PENCIL-SELECTION.md, opening and §4 and SHARED-READOUT.md §3.
The ambient ring at every step is the full real polynomial ring.
Every gate takes two arbitrary linear readouts of all preceding
registers. The program returns the entire space of linear readouts.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev Reg := Submodule ℝ ℝ[X]

abbrev augment (V : Reg) (p : ℝ[X]) : Reg := V ⊔ ℝ ∙ p

abbrev initial : Reg := augment (ℝ ∙ (1 : ℝ[X])) X

inductive Program (U : Reg) : ℕ → Reg → Prop
  | start : Program U 0 U
  | gate {n : ℕ} {V : Reg} {p q : ℝ[X]} :
      Program U n V → p ∈ V → q ∈ V → Program U (n+1) (augment V (p*q))

variable {U V W : Reg} {m n : ℕ} {p q x : ℝ[X]}

lemma old_mem (h : x ∈ V) : x ∈ augment V p := mem_sup_left h

lemma new_mem (V : Reg) (p : ℝ[X]) : p ∈ augment V p :=
  mem_sup_right (mem_span_singleton_self _)

lemma augment_le (h : V ≤ W) (hp : p ∈ W) : augment V p ≤ W :=
  sup_le h ((span_singleton_le_iff_mem _ _).mpr hp)

theorem mem_augment : x ∈ augment V p ↔ ∃ y ∈ V, ∃ a : ℝ, y + a • p = x := by
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,h⟩ := mem_sup.mp hx
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
    exact ⟨y,hy,a,h⟩
  · rintro ⟨y,hy,a,rfl⟩
    exact mem_sup.mpr ⟨y,hy,_,mem_span_singleton.mpr ⟨a,rfl⟩,rfl⟩

theorem augment_eq (h : p - q ∈ V) : augment V p = augment V q := by
  apply le_antisymm
  · refine augment_le le_sup_left ?_
    simpa only [sub_add_cancel] using (augment V q).add_mem (old_mem h) (new_mem V q)
  · refine augment_le le_sup_left ?_
    simpa only [sub_sub_cancel] using (augment V p).sub_mem (new_mem V p) (old_mem h)

theorem compose_program (h : Program U m V) (g : Program V n W) : Program U (m+n) W := by
  induction g with
  | start => exact h
  | gate _ hp hq ih => exact ih.gate hp hq

theorem program_contains (h : Program U m V) : U ≤ V := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact ih.trans le_sup_left

theorem program_pad (h : Program U m V) : Program U (m+1) V := by
  simpa [augment] using h.gate V.zero_mem V.zero_mem

theorem program_finite [FiniteDimensional ℝ U] (h : Program U m V) :
    FiniteDimensional ℝ V := by
  induction h with
  | start => infer_instance
  | gate _ _ _ ih => exact finiteDimensional_sup _ _

theorem rank_augment [FiniteDimensional ℝ V] (h : p ∉ V) :
    finrank ℝ (augment V p) = finrank ℝ V + 1 := by
  have hp : p ≠ 0 := by rintro rfl; exact h V.zero_mem
  have hd : Disjoint V (ℝ ∙ p) := disjoint_span_singleton.mpr fun hx => (h hx).elim
  have he := finrank_sup_add_finrank_inf_eq V (ℝ ∙ p)
  rwa [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hp] at he

theorem rank_augment_le [FiniteDimensional ℝ V] (p : ℝ[X]) :
    finrank ℝ (augment V p) ≤ finrank ℝ V + 1 := by
  by_cases h : p ∈ V
  · have he : augment V p = V := le_antisymm (augment_le le_rfl h) le_sup_left
    rw [he]
    exact Nat.le_succ _
  exact (rank_augment h).le

theorem program_rank [FiniteDimensional ℝ U] (h : Program U m V) :
    finrank ℝ V ≤ finrank ℝ U + m := by
  induction h with
  | start => exact le_rfl
  | @gate n S p q g _ _ ih =>
    let := program_finite g
    exact (rank_augment_le _).trans (Nat.add_le_add_right ih 1)

def bounded (V : Reg) (n : ℕ) : Prop := ∀ p ∈ V, p.natDegree ≤ n

theorem bounded_augment (h : bounded V n) (hp : p.natDegree ≤ n) :
    bounded (augment V p) n := by
  intro x hx
  obtain ⟨y,hy,a,rfl⟩ := mem_augment.mp hx
  exact (natDegree_add_le _ _).trans
    (max_le (h _ hy) ((natDegree_smul_le _ _).trans hp))

theorem bounded_mono (h : bounded V n) (hn : n ≤ m) : bounded V m :=
  fun p hp => (h p hp).trans hn

theorem bounded_constant : bounded (ℝ ∙ (1:ℝ[X])) 0 := by
  intro p hp
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hp
  exact (natDegree_smul_le _ _).trans natDegree_one.le

theorem bounded_initial : bounded initial 1 :=
  bounded_augment (bounded_mono bounded_constant zero_le_one) natDegree_X.le

theorem rank_initial : finrank ℝ initial = 2 := by
  have hx : (X:ℝ[X]) ∉ ℝ ∙ (1:ℝ[X]) := by
    intro h
    simpa using bounded_constant _ h
  rw [initial,rank_augment hx,finrank_span_singleton one_ne_zero]

theorem program_degree (h : Program initial n V) : bounded V (2^n) := by
  induction h with
  | start => simpa using bounded_initial
  | @gate m S p q _ hp hq ih =>
    rw [pow_succ,mul_two]
    exact bounded_augment (bounded_mono ih (Nat.le_add_right _ _))
      (natDegree_mul_le.trans (Nat.add_le_add (ih _ hp) (ih _ hq)))

theorem program_dimension (h : Program initial n V) : finrank ℝ V ≤ n+2 := by
  simpa only [rank_initial,add_comm] using program_rank h

end
end StructureCompetition.PencilSelection
