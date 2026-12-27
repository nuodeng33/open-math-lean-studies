module

public import RankCompetition.NR01.Model
public import StructureCompetition.SemiGeometry.Images
public import Mathlib.Combinatorics.Pigeonhole

/-!
Batching repeated columns changes neither nonnegative rank nor the column vectors tested. A menu of j binary routings has at most 2^j joint patterns. One permutation makes every routing serve all original columns on a single side.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

abbrev Pattern (j : ℕ) := Fin j → Bool
abbrev Slot (n j : ℕ) := Pattern j × Fin n
abbrev Data (n j : ℕ) := Slot n j → Fin n → ℝ

def batch (A : Fin n → Fin n → ℝ) (π : Equiv.Perm (Slot n j)) : Data n j :=
  fun l i => A i (π l).2

def tests (A : Fin n → Fin n → ℝ) (j : ℕ) : Set (Data n j) :=
  range (batch A (j:=j))

theorem extend_pairs {α β : Type*} [Fintype α] (a b : α → β)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ π : Equiv.Perm β, ∀ i, π (a i) = b i := by
  have h (u : Finset α) : ∃ π : Equiv.Perm β, ∀ i ∈ u, π (a i) = b i := by
    induction u using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _,by simp⟩
    | @insert x s hx ih =>
      obtain ⟨π,he⟩ := ih
      refine ⟨π.trans (Equiv.swap (π (a x)) (b x)),?_⟩
      intro i hi
      rw [Equiv.trans_apply]
      rcases Finset.mem_insert.mp hi with rfl|h'
      · exact Equiv.swap_apply_left _ _
      have hn : i ≠ x := fun h => hx (h ▸ h')
      rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne (ha.ne hn))
        (show π (a i) ≠ b x by rw [he _ h'];exact hb.ne hn),he _ h']
  obtain ⟨π,he⟩ := h Finset.univ
  exact ⟨π,fun i => he i (Finset.mem_univ _)⟩

theorem same_pattern (f : Slot n j → Pattern j) :
    ∃ (b : Pattern j) (u : Fin n → Slot n j) (π : Equiv.Perm (Slot n j)),
      (∀ i, f (u i) = b) ∧ ∀ i, (π (u i)).2 = i := by
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card (Pattern j) * n ≤ Fintype.card (Slot n j) by
      rw [Fintype.card_prod,Fintype.card_fin])
  let s := Finset.univ.filter fun x => f x = b
  have hc : n ≤ Fintype.card s := by rwa [Fintype.card_coe]
  let d : Fin n ↪ s := (Fin.castLEEmb hc).trans (Fintype.equivFin s).symm.toEmbedding
  let u (i : Fin n) := (d i).val
  obtain ⟨π,he⟩ := extend_pairs u (fun i => (b,i)) (Subtype.val_injective.comp d.injective)
    (fun _ _ h => (Prod.mk.inj h).2)
  exact ⟨b,u,π,fun i => (Finset.mem_filter.mp (d i).property).2,fun i => by rw [he]⟩

theorem batch_equiv (A : Fin n → Fin n → ℝ) (π : Equiv.Perm (Slot n j)) :
    Factors (fun i l => batch A π l i) r ↔ Factors A r := by
  let z : Pattern j := fun _ => false
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    refine ⟨a,fun k i => b k (π.symm (z,i)),ha,fun k i => hb k _,fun i l => ?_⟩
    simpa only [batch,π.apply_symm_apply] using he i (π.symm (z,l))
  rintro ⟨a,b,ha,hb,he⟩
  exact ⟨a,fun k l => b k (π l).2,ha,fun k l => hb k _,fun i l => he i _⟩

end RankCompetition.NR01.Shared
