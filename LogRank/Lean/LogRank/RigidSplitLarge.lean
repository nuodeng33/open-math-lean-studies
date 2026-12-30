module

public import LogRank.RigidSplitQuotient

/-! A column with at least k nonzero coefficients forces k basis
directions to represent it modulo the selected relations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open Finset Matrix Module

variable {X Y I : Type} {s k : ℕ} {v : Fin s → X → ℝ} {w : Y → X → ℝ}
  {b : Y → Fin s → ℝ}

private theorem parallel (hb : ∀ y, synthesis v *ᵥ b y = w y)
    (c : I → Y)
    (hc : Submodule.span ℝ (Set.range ((relation ∘ b) ∘ c)) =
      Submodule.span ℝ (Set.range (relation ∘ b)))
    (y : Y) (i : Fin s) (hi : b y i ≠ 0) :
    ∃ a : ℝ, w y - a • v i ∈ Submodule.span ℝ (Set.range (w ∘ c)) := by
  let U := Submodule.span ℝ (Set.range (w ∘ c))
  let W := U ⊔ Submodule.span ℝ ({v i} : Set (X → ℝ))
  let g := (synthesis v).mulVecLin.comp (slice i)
  have eval_g (j : Y) : g (relation (b j)) = b j i • (w j - b j i • v i) := by
    rw [show g (relation (b j)) = synthesis v *ᵥ slice i (relation (b j)) from rfl,
      slice_relation,mulVec_smul,mulVec_sub,synth_single,hb]
  have hv : v i ∈ W := (show Submodule.span ℝ ({v i} : Set (X → ℝ)) ≤ W from le_sup_right) (Submodule.subset_span (Set.mem_singleton _))
  have hw : Submodule.span ℝ (Set.range (relation ∘ b)) ≤ W.comap g := by
    rw [← hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change g (relation (b (c j))) ∈ W
    rw [eval_g]
    exact W.smul_mem _ (W.sub_mem
      (show w (c j) ∈ W from (show U ≤ W from le_sup_left) (show w (c j) ∈ U from
        Submodule.subset_span ⟨j,rfl⟩)) (W.smul_mem _ hv))
  have hy : g (relation (b y)) ∈ W :=
    hw (Submodule.subset_span ⟨y,rfl⟩)
  rw [eval_g,W.smul_mem_iff hi] at hy
  have hm : w y ∈ W := by
    simpa only [sub_add_cancel] using W.add_mem hy (W.smul_mem (b y i) hv)
  obtain ⟨u,hu,z,hz,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨a,?_⟩
  rw [← he,add_sub_cancel_right]
  exact hu

theorem large_rank [Fintype X] [Fintype Y] (hv : LinearIndependent ℝ v)
    (hv' : ∀ i, v i * v i = 1) (hw : ∀ y, w y * w y = 1)
    (hb : ∀ y, synthesis v *ᵥ b y = w y)
    (h : ∀ y, ∃ e : Fin k ↪ Fin s, ∀ j, b y (e j) ≠ 0) :
    finrank ℝ (Submodule.span ℝ (Set.range w)) * (k-1) ≤
      finrank ℝ (LinearMap.ker (realize v).mulVecLin) * k := by
  let M : Matrix (Slot s) Y ℝ := (Matrix.of (relation ∘ b))ᵀ
  obtain ⟨c,_,hc⟩ := code_columns M
  have hk : M.rank ≤ finrank ℝ (LinearMap.ker (realize v).mulVecLin) := by
    rw [← finrank_span_range_col]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact relation_ker hv' (b := b y) (by rw [hb,hw])
  let U := Submodule.span ℝ (Set.range (w ∘ c))
  have hu : U ≤ Submodule.span ℝ (Set.range w) :=
    Submodule.span_mono (Set.range_comp_subset_range _ _)
  have hm : finrank ℝ U ≤ M.rank :=
    (finrank_range_le_card (R := ℝ) (w ∘ c)).trans_eq (Fintype.card_fin _)
  apply le_trans _ (Nat.mul_le_mul_right _ (hm.trans hk))
  apply parallel_count hv w hu
  intro y
  obtain ⟨e,he⟩ := h y
  exact ⟨e,fun j => parallel hb c hc y _ (he j)⟩

end LogRank.Layers.Split
