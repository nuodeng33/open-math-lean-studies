module

public import LogRank.JetRankCross

/-! Column spans remain small under simultaneous linear maps, individual rescaling, and sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {K L Y : Type} [Fintype K]

theorem listRank_map (A : (K → ℝ) →ₗ[ℝ] (L → ℝ)) (b : Y → K → ℝ) :
    listRank (fun y => A (b y)) ≤ listRank b := by
  have hm := Submodule.finrank_map_le A (Submodule.span ℝ (Set.range b))
  rw [Submodule.map_span,← Set.range_comp] at hm
  exact hm

theorem listRank_mulVec (D : Matrix L K ℝ) (b : Y → K → ℝ) :
    listRank (fun y => D *ᵥ b y) ≤ listRank b :=
  listRank_map D.mulVecLin b

theorem listRank_reindex (f : L → K) (b : Y → K → ℝ) :
    listRank (fun y => b y ∘ f) ≤ listRank b :=
  listRank_map (LinearMap.funLeft ℝ ℝ f) b

theorem listRank_smul (a : Y → ℝ) (b : Y → K → ℝ) :
    listRank (fun y => a y • b y) ≤ listRank b := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact Submodule.smul_mem _ (a y) (Submodule.subset_span (Set.mem_range_self y))

theorem listRank_add (b c : Y → K → ℝ) :
    listRank (fun y => b y + c y) ≤ listRank b + listRank c := by
  let S := Submodule.span ℝ (Set.range b)
  let T := Submodule.span ℝ (Set.range c)
  have he : Submodule.span ℝ (Set.range (fun y => b y + c y)) ≤ S ⊔ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have hb : b y ∈ S := Submodule.subset_span (Set.mem_range_self y)
    have hc : c y ∈ T := Submodule.subset_span (Set.mem_range_self y)
    exact Submodule.add_mem _ (Submodule.mem_sup_left hb) (Submodule.mem_sup_right hc)
  exact (Submodule.finrank_mono he).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq S T).le)

theorem listRank_factor (b : Y → K → ℝ) :
    ∃ D : Matrix K (Fin (listRank b)) ℝ, ∃ c : Y → Fin (listRank b) → ℝ,
      ∀ i, b i = D *ᵥ c i := by
  obtain ⟨D,he⟩ := Angle.basis_matrix (Submodule.span ℝ (Set.range b))
  have hh (i : Y) : ∃ c, D *ᵥ c = b i := he.ge (Submodule.subset_span ⟨i,rfl⟩)
  choose c hc using hh
  exact ⟨D,c,fun i => (hc i).symm⟩

omit [Fintype K] in
theorem listRank_generated [Fintype L] (D : Matrix K L ℝ) (c : Y → L → ℝ) :
    listRank (fun i => D *ᵥ c i) ≤ Fintype.card L := by
  have he : Submodule.span ℝ (Set.range (fun i => D *ᵥ c i)) ≤ D.mulVecLin.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨c i,rfl⟩
  exact (Submodule.finrank_mono he).trans
    ((Matrix.finrank_range_mulVecLin D).trans_le D.rank_le_card_width)

end LogRank.Jet
