module

public import TensorFrontiers.TR10.Cubic.Normalize.Rigid

/-! Clique support and three-column independence certify the projective square locus and its reducedness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] {p : κ → α → ℂ}
    {c : κ → ℂ} {V : Submodule ℂ (α → ℂ)}

def supp (x : α → ℂ) : Finset α := univ.filter fun i => x i ≠ 0

omit [DecidableEq α] in
@[simp] theorem in_supp {x : α → ℂ} {i : α} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

def shares (p : κ → α → ℂ) (i j : α) : Prop :=
  ∃ t, p t i ≠ 0 ∧ p t j ≠ 0

def clique (p : κ → α → ℂ) (J : Finset α) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, shares p i j

/-- Combinatorial and linear conditions on tetrahedral columns. The
minimum support follows, for example, from three-column independence
of the matrix defining V. -/
structure Tetra (p : κ → α → ℂ) (V : Submodule ℂ (α → ℂ)) : Prop where
  four : ∀ t, (supp (p t)).card = 4
  different : Function.Injective (fun t => supp (p t))
  inside : ∀ t, p t ∈ V
  minimum : ∀ v ∈ V, v ≠ 0 → 4 ≤ (supp v).card
  bound : ∀ J, clique p J → J.card ≤ 4
  fill : ∀ J, clique p J → J.card = 4 → ∃ t, supp (p t) = J

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] in
theorem Tetra.nonzero (h : Tetra p V) (t : κ) : p t ≠ 0 := by
  intro he
  have ht := h.four t
  simp [he, supp] at ht

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] in
theorem Tetra.separate (h : Tetra p V) (f t : κ) (hne : f ≠ t) :
    ∃ i, p f i ≠ 0 ∧ p t i = 0 := by
  by_contra! hn
  have he : supp (p f) ⊆ supp (p t) := by
    intro i hi
    exact in_supp.mpr (hn _ (in_supp.mp hi))
  exact hne (h.different (Finset.eq_of_subset_of_card_le he (by rw [h.four, h.four])))

omit [Fintype κ] [DecidableEq κ] in
theorem Tetra.scalar (h : Tetra p V) (t : κ) {v : α → ℂ} (hv : v ∈ V)
    (hs : supp v ⊆ supp (p t)) : ∃ a : ℂ, v = a • p t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.nonzero t)
  change p t i ≠ 0 at hi
  let a := v i / p t i
  refine ⟨a, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hl := h.minimum _ (V.sub_mem hv (V.smul_mem a (h.inside t))) hn
  have hu : supp (v - a • p t) ⊆ (supp (p t)).erase i := by
    intro j hj
    have he := in_supp.mp hj
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
    apply mem_erase.mpr
    constructor
    · rintro rfl
      exact he (sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm)
    by_contra hz
    have h₁ : v j = 0 := not_not.mp fun h' => hz (hs (in_supp.mpr h'))
    have h₂ : p t j = 0 := not_not.mp fun h' => hz (in_supp.mpr h')
    simp [h₁, h₂] at he
  have hcard := Finset.card_le_card hu
  have he := Finset.card_erase_add_one (in_supp.mpr hi)
  rw [h.four] at he
  omega

omit [DecidableEq κ] [DecidableEq α] in
theorem Tetra.properties (h : Tetra p V) {Q : α → α → ℂ} (hQ : Q ∈ squares p) :
    (∀ i, Q i ∈ V) ∧ (∀ i j, Q i j ≠ 0 → shares p i j) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hQ
  constructor
  · intro i
    have he : (∑ t, a t • sq (p t)) i = ∑ t, (a t * p t i) • p t := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, mul_assoc]
    rw [he]
    exact V.sum_mem fun t _ => V.smul_mem _ (h.inside t)
  · intro i j hn
    by_contra hu
    apply hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]
    apply Finset.sum_eq_zero
    intro t _
    by_cases hi : p t i = 0
    · simp [hi]
    have hj : p t j = 0 := not_not.mp fun e => hu ⟨t, hi, e⟩
    simp [hj]

omit [DecidableEq κ] in
theorem Tetra.points (h : Tetra p V) (v : α → ℂ) (hv : v ≠ 0)
    (hs : sq v ∈ squares p) : ∃ t, ∃ a : ℂ, v = a • p t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have ha : v i ≠ 0 := hi
  have hc : v ∈ V := by
    have hb : v i • v ∈ V := (h.properties hs).1 i
    have hd := V.smul_mem (v i)⁻¹ hb
    rwa [inv_smul_smul₀ ha] at hd
  have hcl : clique p (supp v) :=
    fun _ he _ hf => (h.properties hs).2 _ _ (mul_ne_zero (in_supp.mp he) (in_supp.mp hf))
  obtain ⟨t, ht⟩ := h.fill _ hcl (le_antisymm (h.bound _ hcl) (h.minimum v hc hv))
  exact ⟨t, h.scalar t hc ht.symm.subset⟩

omit [DecidableEq κ] in
theorem Tetra.tangent (h : Tetra p V) (t : κ) (v : α → ℂ)
    (hs : (fun i j => p t i * v j + v i * p t j) ∈ squares p) :
    ∃ a : ℂ, v = a • p t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.nonzero t)
  have ha : p t i ≠ 0 := hi
  have hv : v ∈ V := by
    have hb : p t i • v + v i • p t ∈ V := (h.properties hs).1 i
    have hd := V.smul_mem (p t i)⁻¹ (V.sub_mem hb (V.smul_mem (v i) (h.inside t)))
    rwa [add_sub_cancel_right, inv_smul_smul₀ ha] at hd
  apply h.scalar t hv
  intro j hj
  by_contra hnj
  have hz : p t j = 0 := not_not.mp fun e => hnj (in_supp.mpr e)
  have hed (a : α) (h₁ : a ∈ supp (p t)) : shares p a j := by
    apply (h.properties hs).2
    rw [hz, mul_zero, add_zero]
    exact mul_ne_zero (in_supp.mp h₁) (in_supp.mp hj)
  have hcl : clique p (insert j (supp (p t))) := by
    intro a ha' b hb'
    rcases mem_insert.mp ha' with rfl|hma
    · rcases mem_insert.mp hb' with rfl|hb'
      · obtain ⟨k, _, hk⟩ := hed i (in_supp.mpr ha)
        exact ⟨k, hk, hk⟩
      obtain ⟨k, hk, hs⟩ := hed b hb'
      exact ⟨k, hs, hk⟩
    rcases mem_insert.mp hb' with rfl|hb'
    · exact hed _ hma
    exact ⟨t, in_supp.mp hma, in_supp.mp hb'⟩
  have hu := h.bound _ hcl
  rw [card_insert_of_notMem hnj, h.four] at hu
  omega

end TensorFrontiers.TR10.Cubic.Normalize
