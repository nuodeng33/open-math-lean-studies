module

public import TensorFrontiers.TR10.Cubic.Normalize.Outside

/-! An elementary elimination bound for symmetric stresses using an ordering of a patch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)}
    {S : Finset κ} {N : Finset α}

def pairedOn (p : κ → α → ℂ) (S : Finset κ) (i j : α) : Prop :=
  ∃ t ∈ S, p t i ≠ 0 ∧ p t j ≠ 0

/-- Symmetric matrices satisfying the row equations, supported on the
tetrahedral edges, with diagonal entries allowed on covered vertices. -/
def stresses (p : κ → α → ℂ) (S : Finset κ) (V : Submodule ℂ (α → ℂ)) :
    Submodule ℂ (α → α → ℂ) where
  carrier := {M | (∀ i, M i ∈ V) ∧ (∀ i j, M i j = M j i) ∧
    ∀ i j, ¬ pairedOn p S i j → M i j = 0}
  zero_mem' := ⟨fun _ => V.zero_mem, fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro X Y h k
    refine ⟨fun i => V.add_mem (h.1 i) (k.1 i), ?_, ?_⟩
    · intro i j
      simp only [Pi.add_apply, h.2.1 i j, k.2.1 i j]
    intro i j he
    simp [h.2.2 i j he, k.2.2 i j he]
  smul_mem' := by
    intro a X h
    refine ⟨fun i => V.smul_mem _ (h.1 i), ?_, ?_⟩
    · intro i j
      simp only [Pi.smul_apply, h.2.1 i j]
    intro i j he
    simp [h.2.2 i j he]

def lowerRow (p : κ → α → ℂ) (S : Finset κ) (ord : α → ℕ) (i : α) : Finset α :=
  univ.filter fun j => ord j ≤ ord i ∧ pairedOn p S i j

/-- A purely graph-theoretic budget. Process the vertices in decreasing
order. In each row, three remaining entries are determined by membership
in V, because V has no nonzero vector supported on at most three entries. -/
def Budget (p : κ → α → ℂ) (S : Finset κ) (N : Finset α) : Prop :=
  ∃ ord : α → ℕ, (∑ i ∈ N, ((lowerRow p S ord i).card - 3)) + 1 ≤ S.card

omit [Fintype κ] [DecidableEq κ] in
theorem stress_detect (ht : Tetra p V) (hN : Region p S N) (ord : α → ℕ)
    (K : α → Finset α)
    (hK : ∀ i, (lowerRow p S ord i \ K i).card ≤ 3)
    (A : α → α → ℂ) (ha : A ∈ stresses p S V)
    (hz : ∀ i ∈ N, ∀ j ∈ K i, A i j = 0) :
    A = 0 := by
  by_contra hn
  let U := univ.filter fun i => A i ≠ 0
  have hnU : U.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image U ord hnU
  have hni := (mem_filter.mp hi).2
  have hed (j : α) (he : A i j ≠ 0) : pairedOn p S i j :=
    not_not.mp fun hp => he (ha.2.2 i j hp)
  have hiN : i ∈ N := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hni
    obtain ⟨f, hf, hfi, _⟩ := hed j hj
    exact (hN.cover i).mpr ⟨f,hf,hfi⟩
  have hsub : supp (A i) ⊆ lowerRow p S ord i \ K i := by
    intro j hj
    have hne := in_supp.mp hj
    have hjU : j ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _, fun he => hne ?_⟩
      rw [ha.2.1 i j, he]
      rfl
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm j hjU, hed j hne⟩,
      fun e => hne (hz i hiN j e)⟩
  have hle := (Finset.card_le_card hsub).trans (hK i)
  have hb := ht.minimum _ (ha.1 i) hni
  omega

omit [Fintype κ] [DecidableEq κ] in
theorem stress_rank (ht : Tetra p V) (hN : Region p S N) (h : Budget p S N) :
    finrank ℂ (stresses p S V) + 1 ≤ S.card := by
  obtain ⟨ord, ho⟩ := h
  choose K hK hk using fun i => Finset.exists_subset_card_eq
    (show (lowerRow p S ord i).card - 3 ≤ (lowerRow p S ord i).card from Nat.sub_le _ _)
  have hs (i : α) : (lowerRow p S ord i \ K i).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset (hK i), hk]
    omega
  let E := N.biUnion fun i => (K i).image fun j => (i,j)
  have hcard : E.card + 1 ≤ S.card := by
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le) _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.sum_le_sum ?_) _) ho
    intro i _
    exact Finset.card_image_le.trans (hk i).le
  let L : ↥(stresses p S V) →ₗ[ℂ] (↥E → ℂ) :=
    { toFun := fun A e => A.val e.val.1 e.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro A ha
    show A = 0
    apply Subtype.ext
    apply stress_detect ht hN ord K hs A.val A.property
    intro i hi j hj
    have he : (i,j) ∈ E := mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
    exact congrFun (show L A = 0 from ha) ⟨(i,j),he⟩
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi, Fintype.card_coe] at hl
  exact (Nat.add_le_add_right hl _).trans hcard

end TensorFrontiers.TR10.Cubic.Normalize
