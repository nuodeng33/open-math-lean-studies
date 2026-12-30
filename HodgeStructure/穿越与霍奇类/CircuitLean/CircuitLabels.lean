import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Sign

/-! On a set of received positions a fixed single emits its own label.
An edge sends one label to its opposite endpoint. -/

namespace CircuitLabels

open Finset Equiv
noncomputable section

variable {I : Type*}

abbrev Row (I : Type*) := (I → I) × Finset I

def Valid (m : Row I) : Prop :=
  Function.Involutive m.1 ∧ ∀ i ∈ m.2, m.1 i = i

def Hit (m : Row I) (S : Finset I) : Prop :=
  Valid m ∧
  (∀ i, m.1 i = i → (i ∈ S ↔ i ∈ m.2)) ∧
  ∀ i, m.1 i ≠ i → (i ∈ S ↔ m.1 i ∉ S)

theorem emitted {m : Row I} {S : Finset I} (h : Hit m S)
    {i : I} (hi : i ∈ S) : m.1 i = i ∨ m.1 i ∉ S := by
  by_cases e : m.1 i = i
  · exact Or.inl e
  · exact Or.inr ((h.2.2 i e).mp hi)

theorem forced {m n : Row I} {S : Finset I} (h : Hit m S) (g : Hit n S)
    (eq : ∀ i ∈ S, m.1 i = n.1 i) {i : I} (ne : m.1 i ≠ i) :
    m.1 i = n.1 i := by
  by_cases hi : i ∈ S
  · exact eq _ hi
  have hp : m.1 i ∈ S := by
    by_contra no
    exact hi ((h.2.2 i ne).mpr no)
  have he := eq _ hp
  rw [h.1.1 i] at he
  exact (congrArg n.1 he).trans (g.1.1 _) |>.symm

theorem unique {m n : Row I} {S : Finset I} (h : Hit m S) (g : Hit n S)
    (eq : ∀ i ∈ S, m.1 i = n.1 i) : m = n := by
  have he : m.1 = n.1 := by
    funext i
    by_cases e : m.1 i = i
    · by_cases d : n.1 i = i
      · exact e.trans d.symm
      · exact (forced g h (fun j hj => (eq j hj).symm) d).symm
    exact forced h g eq e
  refine Prod.ext he ?_
  ext i
  constructor
  · intro hi
    have hm := h.1.2 i hi
    exact (g.2.1 i (he ▸ hm)).mp ((h.2.1 i hm).mpr hi)
  · intro hi
    have hn := g.1.2 i hi
    exact (h.2.1 i (he.symm ▸ hn)).mp ((g.2.1 i hn).mpr hi)

variable [DecidableEq I]

def pair (i j : I) : Row I :=
  (swap i j, if i = j then {i} else ∅)

@[simp] theorem pair_label (i j : I) : (pair i j).1 i = j := swap_apply_left _ _

theorem pair_symm (i j : I) : pair i j = pair j i := by
  by_cases e : i = j
  · rw [e]
  simp [pair,e,Ne.symm e,swap_comm i j]

theorem pair_hit (i j : I) : Hit (pair i j) {i} := by
  by_cases e : i = j
  · subst j; simp [Hit,Valid,pair,Function.Involutive]
  refine ⟨⟨fun k => swap_apply_self _ _ _,?_⟩,?_,?_⟩
  · simp [pair,e]
  · intro k hk
    have hki : k ≠ i := by
      intro eq
      subst k
      rw [pair_label] at hk
      exact e hk.symm
    simp [pair,e,hki]
  · intro k hk
    by_cases ki : k = i
    · subst k; simp [Ne.symm e]
    by_cases kj : k = j
    · subst k; simp [pair,Ne.symm e]
    exact (hk (swap_apply_of_ne_of_ne ki kj)).elim

theorem hit_pair {m : Row I} {i : I} (h : Hit m {i}) : m = pair i (m.1 i) := by
  apply unique h (pair_hit _ _)
  simp

omit [DecidableEq I] in
theorem some_hit [Fintype I] [LinearOrder I] {m : Row I} (h : Valid m) : ∃ S, Hit m S := by
  let S := univ.filter fun i => i ∈ m.2 ∨ i < m.1 i
  refine ⟨S,h,?_,?_⟩
  · intro i e
    simp [S,e]
  · intro i e
    have hi : i ∉ m.2 := fun a => e (h.2 i a)
    have hj : m.1 i ∉ m.2 := by
      intro a
      exact e ((h.2 _ a).symm.trans (h.1 _))
    simp [S,hi,hj,h.1 i,not_lt,le_iff_lt_or_eq,e.symm]

end
end CircuitLabels
