module

public import TensorFrontiers.TR10.Cubic.Normalize.StarRank

/-! Outside-star face propagation and a lower bound on the span of local squares. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {c : κ → ℂ} {V : Submodule ℂ (α → ℂ)}
    {S : Finset κ} {i : α}

omit [DecidableEq α] in
theorem dot_pad (K : Finset α) (v : ↥K → ℂ) (x : α → ℂ) :
    x ⬝ᵥ pad K v = (cut K x) ⬝ᵥ v := by
  rw [dotProduct]
  have he : (∑ i, x i * pad K v i) = ∑ i ∈ K, x i * pad K v i := by
    symm
    apply Finset.sum_subset (subset_univ K)
    intro i _ hi
    rw [pad_out K _ _ hi, mul_zero]
  rw [he, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun i _ => by rw [pad_mem K _ _ i.property]; rfl

omit [Fintype κ] [DecidableEq κ] in
theorem Tetra.clear (ht : Tetra p V) (K : Finset α) (hk : K.card ≤ 3)
    (x : α → ℂ) :
    ∃ y : α → ℂ, (∀ i ∈ K, y i = 0) ∧ ∀ v ∈ V, v ⬝ᵥ y = v ⬝ᵥ x := by
  let L := (cut Kᶜ).domRestrict V
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    show v = 0
    apply Subtype.ext
    change v.val = 0
    by_contra hn
    have hle : supp v.val ⊆ K := by
      intro i hi
      by_contra he
      exact in_supp.mp hi (congrFun (show L v = 0 from hv) ⟨i,mem_compl.mpr he⟩)
    have h₁ := ht.minimum _ v.property hn
    have h₂ := Finset.card_le_card hle
    omega
  let f : Module.Dual ℂ V :=
    { toFun := fun v => x ⬝ᵥ v.val
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  obtain ⟨g, hg⟩ := LinearMap.dualMap_surjective_of_injective hinj f
  obtain ⟨u, hu⟩ := dual_coords g
  refine ⟨pad Kᶜ u, fun i hi => pad_out _ _ _ (by simp [hi]), ?_⟩
  intro v hv
  rw [dot_pad, dotProduct_comm, ← hu, dotProduct_comm v x]
  exact congrArg (fun l : Module.Dual ℂ V => l ⟨v,hv⟩) hg

theorem outside_kernel (ht : Tetra p V) (ho : Region p Sᶜ (univ.erase i))
    (x : α → ℂ) (hx : ∀ t ∉ S, p t ⬝ᵥ x = 0) :
    ∃ a : ℂ, ∀ t, p t ⬝ᵥ x = a * p t i := by
  obtain ⟨K, hk, _, hprop⟩ := ho.seed ht
  obtain ⟨y, hK, he⟩ := ht.clear K hk.le x
  have hy : ∀ j ∈ univ.erase i, y j = 0 := by
    apply hprop y _ hK
    intro t h
    rw [he _ (ht.inside t), hx _ (mem_compl.mp h)]
  refine ⟨y i, fun t => ?_⟩
  rw [← he _ (ht.inside t), dotProduct, Fintype.sum_eq_single i, mul_comm]
  intro l hl
  rw [hy l (mem_erase.mpr ⟨hl, mem_univ _⟩), mul_zero]

def starSquares (p : κ → α → ℂ) (c : κ → ℂ) (S : Finset κ) :
    (↥S → ℂ) →ₗ[ℂ] (α → α → ℂ) :=
  (squareMap p c).comp (pad S)

theorem star_squares_lower (ht : Tetra p V) (he : SquareExact p c)
    (ho : Region p Sᶜ (univ.erase i)) (hs : ∀ t, t ∈ S ↔ p t i ≠ 0) :
    S.card ≤ finrank ℂ (LinearMap.range (starSquares p c S)) + 1 := by
  by_cases hn : S.Nonempty
  · let a : ↥S → ℂ := fun t => p t i
    have hne : a ≠ 0 := by
      intro hz
      obtain ⟨t, h⟩ := hn
      exact (hs t).mp h (congrFun hz ⟨t,h⟩)
    have hsub : LinearMap.ker (starSquares p c S) ≤ Submodule.span ℂ {a} := by
      intro y hy
      obtain ⟨x, hx⟩ := he (show pad S y ∈ LinearMap.ker (squareMap p c) from hy)
      have hxy (t : κ) : p t ⬝ᵥ x = pad S y t := congrFun hx t
      obtain ⟨b, hb⟩ := outside_kernel ht ho x
        (fun t h => (hxy t).trans (pad_out _ _ _ h))
      apply Submodule.mem_span_singleton.mpr
      refine ⟨b, ?_⟩
      funext t
      change b * p t i = y t
      rw [← hb t, hxy, pad_mem _ _ _ t.property]
    have hker := Submodule.finrank_mono hsub
    rw [finrank_span_singleton hne] at hker
    have hsum := (starSquares p c S).finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_coe] at hsum
    exact hsum.symm.le.trans (Nat.add_le_add_left hker _)
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
  exact Nat.zero_le _

end TensorFrontiers.TR10.Cubic.Normalize
