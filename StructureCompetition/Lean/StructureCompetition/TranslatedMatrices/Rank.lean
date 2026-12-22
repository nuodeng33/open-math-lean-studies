module

public import StructureCompetition.TranslatedMatrices.Annihilator
public import Mathlib.Algebra.Order.Star.Real

/-! Rank at most twice the supporting dimension from a vanishing complementary block. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def Vanishes (W : Space n) (B : Mat n) :=
  ∀ x y, Perp W x → Perp W y → pair B x y = 0

variable {W : Space n} {B : Mat n}

lemma Vanishes.maps_into (h : Vanishes W B) {y : Vec n} (hy : Perp W y) :
    B *ᵥ y ∈ W :=
  perp_dual.mpr fun x hx => h x y hx hy

def images (W : Space n) (B : Mat n) :=
  Submodule.span ℝ (Set.range (fun i : Index W => B *ᵥ axis i.val))

lemma images_dim (W : Space n) (B : Mat n) : finrank ℝ (images W B) ≤ finrank ℝ W := by
  rw [← pivot_card W,← Fintype.card_coe]
  exact finrank_range_le_card (R := ℝ) (fun i : Index W => B *ᵥ axis i.val)

lemma correction_mem (W : Space n) (B : Mat n) (x : Vec n) :
    B *ᵥ correction W x ∈ images W B := by
  rw [correction,mulVec_sum]
  refine Submodule.sum_mem _ ?_
  intro i _
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

lemma Vanishes.support_le (h : Vanishes W B) : support B ≤ W ⊔ images W B := by
  rintro _ ⟨x,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,h.maps_into (corrected_perp W x),_,correction_mem W B x,?_⟩
  rw [mulVec_sub,sub_add_cancel,mulVecLin_apply]

theorem Vanishes.rank_bound (h : Vanishes W B) : B.rank ≤ 2*finrank ℝ W := by
  rw [← support_rank]
  refine (Submodule.finrank_mono h.support_le).trans ?_
  have he := Submodule.finrank_sup_add_finrank_inf_eq W (images W B)
  have hh := (Nat.le_add_right _ _).trans_eq he
  rw [two_mul]
  exact hh.trans (Nat.add_le_add_left (images_dim W B) _)

theorem Vanishes.support (h : Vanishes W B) (hs : B.IsSymm) (hp : B.PosSemidef) :
    support B ≤ W := by
  rintro _ ⟨x,rfl⟩
  refine perp_dual.mpr fun y hy => ?_
  have he : B *ᵥ y = 0 := hp.dotProduct_mulVec_zero_iff.mp (by
    rw [star_trivial]
    exact h _ _ hy hy)
  change pair B y x = 0
  rw [pair_symm hs,pair,he,dotProduct_zero]

end

end StructureCompetition.TranslatedMatrices
