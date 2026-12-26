module

public import RankCompetition.NR01.TransferConflict
public import RankCompetition.NR01.TransferFlagCount

/-! Graph incompatibilities and a single absent triple suffice for the
lower bound. The hypothesis is checked only on the selected masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] {A : V → Finset I}
  {D : Finset I}

def CanAdd (A : V → Finset I) (x : V) (i : I) :=
  i ∉ A x ∧ ∀ j ∈ A x, ∃ y, i ∈ A y ∧ j ∈ A y

def OneTriple (A : V → Finset I) (D : Finset I) :=
  D.card = 3 ∧ (∀ x, ¬ D ⊆ A x) ∧ ∀ x i, CanAdd A x i → D ⊆ insert i (A x)

lemma OneTriple.graph (h : OneTriple A D) : (incompatibility A).Almost A D := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro x i hi j hj he
    exact (mem_filter.mp he).2.resolve_right (fun e => e ⟨x,hi,hj⟩)
  intro x i
  by_cases hi : i ∈ A x
  · exact Or.inl ⟨i,(incompatibility A).refl i,hi⟩
  by_cases hx : CanAdd A x i
  · have he := h.2.2 x i hx
    refine Or.inr ⟨?_,?_⟩
    · by_contra hn
      exact h.2.1 x (fun k hk => (mem_insert.mp (he hk)).resolve_left (by rintro rfl; contradiction))
    intro k hk
    obtain ⟨hn,hk⟩ := mem_erase.mp hk
    exact (mem_insert.mp (he hk)).resolve_left hn
  have hk : ¬∀ j ∈ A x, ∃ y, i ∈ A y ∧ j ∈ A y := fun hv => hx ⟨hi,hv⟩
  push Not at hk
  obtain ⟨j,hj,he⟩ := hk
  exact Or.inl ⟨j,mem_filter.mpr ⟨mem_univ _,
    Or.inr (fun ⟨y,hy,hz⟩ => he y hy hz)⟩,hj⟩

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {M : Fin n → Finset (Fin r)} {T : Finset (Fin r)}

theorem Masks.lower_one_triple (hm : Masks u v M) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (ht : OneTriple M T) : prediction n ≤ r := by
  have h := ht.graph.count (hm.reversible hn hv he)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact prediction_of_capacity hn h

theorem Masks.escape (hm : Masks u v M) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hr : r < prediction n) (h₃ : T.card = 3) (ht : ∀ j, ¬ T ⊆ M j) :
    ∃ x i, CanAdd M x i ∧ ¬T ⊆ insert i (M x) := by
  by_contra! h
  exact hr.not_ge (hm.lower_one_triple hn hv he ⟨h₃,ht,h⟩)

end RankCompetition.NR01.Transfer
