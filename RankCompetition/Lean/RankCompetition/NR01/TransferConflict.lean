module

public import RankCompetition.NR01.TransferGraphBound
public import RankCompetition.NR01.TransferVisible

/-! A necessary obstruction for any counterexample. Here incompatibility
means that two labels never occur together at a selected position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] {A : V → Finset I}

def incompatibility (A : V → Finset I) : Conflicts I where
  near i := univ.filter fun j => i = j ∨ ¬∃ x, i ∈ A x ∧ j ∈ A x
  refl i := by simp
  symm := by
    intro i j h
    obtain ⟨_,e⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases e with e | e
    · exact Or.inl e.symm
    exact Or.inr fun ⟨x,hx,hy⟩ => e ⟨x,hy,hx⟩

def Blocked (A : V → Finset I) :=
  ∀ x i, i ∉ A x → ∃ j ∈ A x, ¬∃ y, i ∈ A y ∧ j ∈ A y

lemma Blocked.state (hb : Blocked A) :
    (incompatibility A).State A univ univ := by
  constructor
  · intro x _ y _ i hi
    exact (hi (mem_univ _)).elim
  · intro x _ i hi j hj h
    exact (mem_filter.mp h).2.resolve_right (fun e => e ⟨x,hi,hj⟩)
  intro x _ i _
  by_cases hi : i ∈ A x
  · exact ⟨i,(incompatibility A).neighbors_mem (mem_univ _),hi⟩
  obtain ⟨j,hj,he⟩ := hb x i hi
  exact ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr he⟩,mem_univ _⟩,hj⟩

theorem Reversible.graph (h : Reversible A) (hb : Blocked A) :
    3*Fintype.card V ≤ budget (Fintype.card I) := by
  simpa using hb.state.bound h

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {M : Fin n → Finset (Fin r)}

theorem Masks.lower_graph (hm : Masks u v M) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hb : Blocked M) : prediction n ≤ r := by
  have h := budget_limit ((hm.reversible hn hv he).graph hb)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact prediction_of_capacity hn (Nat.mul_le_mul (by omega) h)

theorem Masks.obstruction (hm : Masks u v M) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hr : r < prediction n) :
    ∃ x i, i ∉ M x ∧ ∀ j ∈ M x, ∃ y, i ∈ M y ∧ j ∈ M y := by
  have h : ¬Blocked M := fun hb => hr.not_ge (hm.lower_graph hn hv he hb)
  unfold Blocked at h
  push Not at h
  exact h

end RankCompetition.NR01.Transfer
