module

public import TensorFrontiers.TR10.Cubic.Normalize.Tetra

/-! Propagation of vanishing along faces and the three-coordinate test for a tetrahedral region. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] {p : κ → α → ℂ}
    {V : Submodule ℂ (α → ℂ)} {S : Finset κ} {N : Finset α}

/-- A region covered by tetrahedra connected through panels. -/
structure Region (p : κ → α → ℂ) (S : Finset κ) (N : Finset α) : Prop where
  active : S.Nonempty
  cover : ∀ i, i ∈ N ↔ ∃ t ∈ S, p t i ≠ 0
  paths : ∀ f ∈ S, ∀ g ∈ S,
    Relation.ReflTransGen (fun a b => b ∈ S ∧ (supp (p b) \ supp (p a)).card ≤ 1) f g

omit [Fintype κ] [DecidableEq κ] in
theorem Region.inside (h : Region p S N) {t : κ} (ht : t ∈ S) : supp (p t) ⊆ N :=
  fun i hi => (h.cover i).mpr ⟨t, ht, in_supp.mp hi⟩

theorem force_last {a b : Finset α} {u v : α → ℂ} (hu : supp u ⊆ b)
    (h : (b \ a).card ≤ 1) (he : u ⬝ᵥ v = 0) (ha : ∀ i ∈ a, v i = 0) :
    ∀ i ∈ supp u, v i = 0 := by
  intro i hi
  by_cases hia : i ∈ a
  · exact ha _ hia
  have hx : i ∈ b \ a := mem_sdiff.mpr ⟨hu hi, hia⟩
  have hz : u i * v i = 0 := by
    rw [← he]
    symm
    apply Fintype.sum_eq_single i
    intro j hj
    by_cases hja : j ∈ a
    · simp [ha j hja]
    by_cases hju : u j = 0
    · simp [hju]
    have hy : j ∈ b \ a := mem_sdiff.mpr ⟨hu (in_supp.mpr hju), hja⟩
    exact False.elim (hj (Finset.card_le_one.mp h j hy i hx))
  exact (mul_eq_zero.mp hz).resolve_left (in_supp.mp hi)

omit [Fintype κ] [DecidableEq κ] in
theorem Region.seed (h : Region p S N) (ht : Tetra p V) :
    ∃ K : Finset α, K.card = 3 ∧ K ⊆ N ∧ ∀ x : α → ℂ,
      (∀ t ∈ S, p t ⬝ᵥ x = 0) → (∀ i ∈ K, x i = 0) → ∀ i ∈ N, x i = 0 := by
  obtain ⟨f, hf⟩ := h.active
  obtain ⟨v, hv⟩ := Function.ne_iff.mp (ht.nonzero f)
  have hv' : v ∈ supp (p f) := in_supp.mpr hv
  let K := (supp (p f)).erase v
  have hk : K.card = 3 := by
    rw [show K = _ from rfl, card_erase_of_mem hv', ht.four]
  refine ⟨K, hk, Finset.Subset.trans (erase_subset _ _) (h.inside hf),
    fun x hx hz j hj => ?_⟩
  obtain ⟨g, hg, hgj⟩ := (h.cover j).mp hj
  have hb : (supp (p f) \ K).card ≤ 1 := by
    have hsub : supp (p f) \ K ⊆ {v} := by
      intro u hu
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact (mem_sdiff.mp hu).2 (mem_erase.mpr ⟨hne, (mem_sdiff.mp hu).1⟩)
    exact (Finset.card_le_card hsub).trans (by simp)
  have prop (t : κ) (ht' : t ∈ S) : ∀ i ∈ supp (p t), x i = 0 := by
    have hh := h.paths f hf t ht'
    clear ht'
    induction hh with
    | refl => exact force_last le_rfl hb (hx f hf) hz
    | tail _ hed ih => exact force_last le_rfl hed.2 (hx _ hed.1) ih
  exact prop g hg j (in_supp.mpr hgj)

omit [Fintype κ] [DecidableEq κ] in
theorem Region.span_inside (h : Region p S N)
    {v : α → ℂ} (hv : v ∈ Submodule.span ℂ (Set.range fun t : ↥S => p t)) :
    supp v ⊆ N := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  intro i hi
  by_contra hn
  apply in_supp.mp hi
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hzero : p t i = 0 :=
    not_not.mp fun hh => hn ((h.cover i).mpr ⟨t, t.property, hh⟩)
  simp [hzero]

end TensorFrontiers.TR10.Cubic.Normalize
