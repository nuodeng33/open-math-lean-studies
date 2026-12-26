module

public import RankCompetition.NR01.TransferCycles
public import RankCompetition.NR01.TransferFlag

/-! If the visible-mask test fails below the proposed rank, one
exceptional set of any size cannot explain all local failures of
pairwise blocking. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V]
  {A : V → Finset I} {D : Finset I}

def Exceptional (A : V → Finset I) (D : Finset I) :=
  3 ≤ D.card ∧ (∀ x, ¬D ⊆ A x) ∧ ∀ x i, CanAdd A x i → D ⊆ insert i (A x)

lemma Exceptional.graph (h : Exceptional A D) :
    (incompatibility A).Extra A univ univ D := by
  refine ⟨h.1,subset_univ _,?_,?_,fun x _ => h.2.1 x,?_⟩
  · intro _ _ _ _ k hk
    exact (hk (mem_univ _)).elim
  · intro x _ i hi j hj he
    exact (mem_filter.mp he).2.resolve_right (fun e => e ⟨x,hi,hj⟩)
  intro x _ i hi
  by_cases hk : i ∈ A x
  · exact Or.inl ⟨i,(incompatibility A).neighbors_mem hi,hk⟩
  by_cases hx : CanAdd A x i
  · have he := h.2.2 x i hx
    refine Or.inr ⟨?_,?_⟩
    · by_contra hn
      exact h.2.1 x (fun k hk => (mem_insert.mp (he hk)).resolve_left (by rintro rfl; contradiction))
    intro k hk
    obtain ⟨hn,hk⟩ := mem_erase.mp hk
    exact (mem_insert.mp (he hk)).resolve_left hn
  have ht : ¬∀ j ∈ A x, ∃ y, i ∈ A y ∧ j ∈ A y := fun hv => hx ⟨hk,hv⟩
  push Not at ht
  obtain ⟨j,hj,he⟩ := ht
  exact Or.inl ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    Or.inr (fun ⟨y,hy,hz⟩ => he y hy hz)⟩,mem_univ _⟩,hj⟩

theorem Reversible.exceptional (h : Reversible A) (hd : Exceptional A D) :
    8*Fintype.card V^2 ≤ (8+Fintype.card I%2)*2^Fintype.card I := by
  have he := hd.graph.bound h
  rw [card_univ,card_univ] at he
  exact budget_equivalence.mpr he

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {M : Fin n → Finset (Fin r)} {T : Finset (Fin r)}

theorem Masks.lower_exceptional (hm : Masks u v M) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (ht : Exceptional M T) : prediction n ≤ r := by
  have h := (hm.reversible hn hv he).exceptional ht
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact prediction_of_capacity hn h

theorem Masks.avoid (hm : Masks u v M) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hr : r < prediction n) (h₃ : 3 ≤ T.card) (ht : ∀ j, ¬ T ⊆ M j) :
    ∃ x i, CanAdd M x i ∧ ¬T ⊆ insert i (M x) := by
  by_contra! h
  exact hr.not_ge (hm.lower_exceptional hn hv he ⟨h₃,ht,h⟩)

end RankCompetition.NR01.Transfer
