module

public import StructureCompetition.TranslatedMatrices.Mixed

/-! The three support conclusions for a decomposition into a summand and the remainder. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A B : Mat n} {κ : ℝ}

lemma zero_rank (h : A.rank = 0) : A = 0 := by
  ext i j
  by_contra he
  have hn : (A *ᵥ axis j) i ≠ 0 := by
    rw [axis,Matrix.mulVec_single_one]
    exact he
  obtain ⟨k,_,_⟩ := pivot_above (show A *ᵥ axis j ∈ support A from ⟨_,rfl⟩) hn
  have hp := Finset.card_pos.mpr (show (pivots (support A)).Nonempty from ⟨_,k.property⟩)
  rw [pivot_card,support_rank,h] at hp
  exact hp.false

theorem complementary (hs : A.IsSymm) (ha : Lower A κ) (hb : Lower B κ)
    (hk : 2*((A+B).rank:ℝ) < κ) :
    Vanishes (support (A+B)) A ∧ A.rank ≤ 2*(A+B).rank := by
  have hh := vanishes hs ha hb hk
  exact ⟨hh,by simpa only [support_rank] using hh.rank_bound⟩

theorem zero_total (hs : A.IsSymm) (ha : Lower A κ) (hb : Lower B κ)
    (hk : 0 < κ) (hz : (A+B).rank = 0) : A = 0 := by
  have hh := (complementary hs ha hb (by simpa [hz] using hk)).2
  rw [hz,mul_zero] at hh
  exact zero_rank (Nat.eq_zero_of_le_zero hh)

theorem common_support (hs : A.IsSymm) (ha : Lower A κ) (hb : Lower B κ) (hp : 0 < κ)
    (hk : 4*((A+B).rank:ℝ)-2 < κ) :
    A.PosSemidef ∧ support A ≤ support (A+B) := by
  by_cases h : (A+B).rank = 0
  · have he := zero_total hs ha hb hp h
    rw [he]
    exact ⟨Matrix.PosSemidef.zero,by simp [support]⟩
  have h1 : 1 ≤ ((A+B).rank:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  obtain ⟨hv,hr⟩ := complementary hs ha hb (by linarith)
  have h2 : 2*((A.rank-1 : ℕ):ℝ) < κ := by
    have hl : (A.rank-1:ℕ) + 1 ≤ 2*(A+B).rank := by omega
    have hl' : ((A.rank-1 : ℕ):ℝ)+1 ≤ 2*((A+B).rank:ℝ) := by exact_mod_cast hl
    linarith
  have hh := positive hs ha h2
  exact ⟨hh,hv.support hs hh⟩

end

end StructureCompetition.TranslatedMatrices
