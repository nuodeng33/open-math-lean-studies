module

public import StructureCompetition.TranslatedMatrices.Last

/-! The complementary block vanishes at exponent strictly larger than twice the rank. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A B : Mat n} {κ : ℝ}

lemma mixed_entries {W : Space n} {p q : Vec n} {t : ℝ} (h : ℕ) (A : Mat n)
    (hp : Perp W (stretch t p)) (hq : Perp W (stretch t q)) :
    pair A (stretch t p) ((t^h)⁻¹ • stretch t q) =
    ∑ a, ∑ b, (t^h)⁻¹ * (stretch t p a * stretch t q b * block A W a b) := by
  change stretch t p ⬝ᵥ A *ᵥ ((t^h)⁻¹ • stretch t q) = _
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul]
  change (t^h)⁻¹ * pair A (stretch t p) (stretch t q) = _
  simp only [block_expand A hp hq,Finset.mul_sum]

theorem vanishes (hs : A.IsSymm) (ha : Lower A κ) (hb : Lower B κ)
    (hk : 2*((A+B).rank:ℝ) < κ) : Vanishes (support (A+B)) A := by
  let W := support (A+B)
  have hk' : 2*(finrank ℝ W:ℝ) < κ := by rwa [show finrank ℝ W = _ from support_rank _]
  by_contra hn
  obtain ⟨i,j,hij,hm⟩ := highest hn
  let h := i.val+j.val
  have hp : cutoff (pivots W) ∈ bands n (finrank ℝ W) := by
    simpa only [pivot_card] using cutoff_mem (pivots W)
  have hq : cutoff (factors W h j) ∈ bands n (finrank ℝ W+h) :=
    bands_mono (factor_count W (show j.val ≤ h from Nat.le_add_left _ _)) (cutoff_mem _)
  obtain ⟨p,hp₀,hp₁,hp₂⟩ := lift_vanishing (W := W) hp (by omega)
    (fun i => cutoff_zero i.property)
  obtain ⟨q,hq₀,hq₁,hq₂⟩ := lift_vanishing (W := W) hq (by omega)
    (fun i => cutoff_zero (Finset.mem_union_left _ i.property))
  have hh := last_limit hp₀ hq₀ hm
  have hv : ∀ᶠ t in atTop, Perp W ((t^h)⁻¹ • stretch t (q t)) := by
    filter_upwards [hq₂] with t ht
    intro y hy
    rw [smul_dotProduct,ht _ hy,smul_zero]
  have hz := mixed_zero hs ha hb hk' hp₁ (Lift.reduce (d := finrank ℝ W) (r := h) hq₁) hp₂ hv
  refine leading_ne hij (tendsto_nhds_unique hh (hz.congr' ?_))
  filter_upwards [hp₂,hq₂] with t hu hv
  exact mixed_entries h A hu hv

end

end StructureCompetition.TranslatedMatrices
