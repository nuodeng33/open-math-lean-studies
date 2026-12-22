module

public import StructureCompetition.TranslatedMatrices.Common

/-! The finite mixture theorem, retaining summand-specific constants and starting times. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {ι : Type*} {s : Finset ι} {A : ι → Mat n} {κ : ℝ}

def Conclusions (B H : Mat n) (κ : ℝ) :=
  (H.rank = 0 → B = 0) ∧
  (2*(H.rank:ℝ) < κ → Vanishes (support H) B ∧ B.rank ≤ 2*H.rank) ∧
  (4*(H.rank:ℝ)-2 < κ → B.PosSemidef ∧ support B ≤ support H)

theorem summand {B C : Mat n} (hs : B.IsSymm) (hb : Lower B κ) (hc : Lower C κ)
    (hp : 0 < κ) : Conclusions B (B+C) κ :=
  ⟨zero_total hs hb hc hp,complementary hs hb hc,common_support hs hb hc hp⟩

theorem finite_mixture (hp : 0 < κ) (hs : ∀ i ∈ s, (A i).IsSymm) (ha : ∀ i ∈ s, Lower (A i) κ) :
    ∀ i ∈ s, Conclusions (A i) (∑ j ∈ s, A j) κ := by
  intro i hi
  rw [← Finset.add_sum_erase s A hi]
  exact summand (hs i hi) (ha i hi)
    (Lower.sum _ (fun j hj => ha j (Finset.mem_erase.mp hj).2)) hp

theorem mixture [Fintype ι] (hp : 0 < κ) (hs : ∀ i, (A i).IsSymm) (ha : ∀ i, Lower (A i) κ) :
    ∀ i, Conclusions (A i) (∑ j, A j) κ :=
  fun i => finite_mixture hp (fun j _ => hs j) (fun j _ => ha j) i (Finset.mem_univ _)

theorem weighted_lower {B : Mat n} {c : ℝ} (h : Lower B κ) (hc : 0 ≤ c) :
    Lower (c • B) κ := by
  obtain ⟨D,hd,hh⟩ := h
  refine ⟨c*D,mul_nonneg hc hd,?_⟩
  filter_upwards [hh] with t ht
  intro x
  have he : quad (shift (c • B) t) x = c * quad (shift B t) x := by
    rw [shift,Matrix.mul_smul,Matrix.smul_mul,quad,pair,smul_mulVec,dotProduct_smul]
    rfl
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ht x) hc)
  ring

end

end StructureCompetition.TranslatedMatrices
