module

public import TensorFrontiers.TR10.Cubic.Normalize.Maximal
public import TensorFrontiers.TR10.Cubic.Normalize.Region

/-! Removing at most three coordinates of a star preserves the rank of its evaluation matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {c : κ → ℂ} {V : Submodule ℂ (α → ℂ)}
    {S : Finset κ} {N B : Finset α}

/-- Restrict coordinates to B. -/
def cut (B : Finset α) : (α → ℂ) →ₗ[ℂ] (↥B → ℂ) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend by zero outside the selected coordinates. -/
def pad {β : Type} (K : Finset β) : (↥K → ℂ) →ₗ[ℂ] (β → ℂ) where
  toFun v i := if hi : i ∈ K then v ⟨i,hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ K <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : i ∈ K <;> simp [h]

@[simp] theorem pad_mem {β : Type} (K : Finset β) (v : ↥K → ℂ) (i : β) (hi : i ∈ K) :
    pad K v i = v ⟨i,hi⟩ := dite_eq_left hi

@[simp] theorem pad_out {β : Type} (K : Finset β) (v : ↥K → ℂ) (i : β) (hi : i ∉ K) :
    pad K v i = 0 := dite_eq_right hi

omit [Fintype κ] [DecidableEq κ] in
theorem Region.pad_eq (_h : Region p S N) (v : ↥N → ℂ) (t : ↥S) :
    p t ⬝ᵥ pad N v = (starMatrix p S N *ᵥ v) t := by
  rw [dotProduct]
  have he : (∑ i, p t i * pad N v i) = ∑ i ∈ N, p t i * pad N v i := by
    symm
    apply Finset.sum_subset (subset_univ N)
    intro i _ hi
    rw [pad_out N _ _ hi, mul_zero]
  rw [he, ← Finset.sum_attach]
  change _ = ∑ i : ↥N, p t i * v i
  exact Finset.sum_congr rfl fun i _ => by rw [pad_mem N _ _ i.property]

omit [Fintype κ] [DecidableEq κ] in
theorem Region.rank (h : Region p S N) (ht : Tetra p V) :
    N.card ≤ (starMatrix p S N).rank + 3 := by
  obtain ⟨K, hk, _, hprop⟩ := h.seed ht
  let A := starMatrix p S N
  let L : ↥(LinearMap.ker A.mulVecLin) →ₗ[ℂ] (↥K → ℂ) :=
    ((cut K).comp (pad N)).domRestrict _
  have hinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    have he : ∀ t ∈ S, p t ⬝ᵥ pad N v.val = 0 := by
      intro t ht
      rw [h.pad_eq v.val ⟨t,ht⟩]
      exact congrFun (show A *ᵥ v.val = 0 from v.property) ⟨t,ht⟩
    have hK : ∀ i ∈ K, pad N v.val i = 0 :=
      fun i hi => congrFun (show L v = 0 from hv) ⟨i,hi⟩
    show v = 0
    apply Subtype.ext
    funext j
    have hh := hprop _ he hK j j.property
    rwa [pad_mem _ _ _ j.property] at hh
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi, Fintype.card_coe, hk] at hle
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, finrank_pi, Fintype.card_coe] at hd
  exact hd.symm.le.trans (Nat.add_le_add_left hle _)

omit [Fintype κ] [DecidableEq κ] in
theorem Region.full_support (h : Region p S N) (ht : Tetra p V)
    (hB : (N \ B).card ≤ 3) :
    (starMatrix p S N).rank ≤ (starMatrix p S B).rank := by
  let P := Submodule.span ℂ (Set.range fun t : ↥S => p t)
  have hP : P ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact ht.inside _
  have he (J : Finset α) : (starMatrix p S J).rank = finrank ℂ (P.map (cut J)) := by
    rw [← Matrix.finrank_span_range_row, show P = _ from rfl, Submodule.map_span,
      ← Set.range_comp]
    rfl
  rw [he, he, ← LinearMap.range_domRestrict]
  let L := (cut B).domRestrict P
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    show v = 0
    apply Subtype.ext
    change v.val = 0
    by_contra he
    have hle : supp v.val ⊆ N \ B := by
      intro i hi
      refine mem_sdiff.mpr ⟨h.span_inside v.property hi, fun hb => ?_⟩
      exact in_supp.mp hi (congrFun (show L v = 0 from hv) ⟨i, hb⟩)
    have h₁ := ht.minimum _ (hP v.property) he
    have h₂ := Finset.card_le_card hle
    omega
  have hc := LinearMap.finrank_range_of_inj hinj
  rw [show L = _ from rfl, LinearMap.range_domRestrict] at hc
  rw [LinearMap.range_domRestrict, hc]
  exact Submodule.finrank_map_le _ _

omit [Fintype κ] [DecidableEq κ] in
theorem Region.enough (h : Region p S N) (ht : Tetra p V)
    (hB : (N \ B).card ≤ 3) (hcount : S.card + 6 ≤ 2 * N.card) :
    S.card ≤ 2 * (starMatrix p S B).rank := by
  have hc := h.rank ht
  have hle := h.full_support ht hB
  omega

end TensorFrontiers.TR10.Cubic.Normalize
