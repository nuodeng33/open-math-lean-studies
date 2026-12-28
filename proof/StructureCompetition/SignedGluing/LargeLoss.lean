module

public import StructureCompetition.SignedGluing.Glues

/-!
# The estimates away from the small-error neighborhood

SIGNED-GLUING.md §2. One fixed monic product and one fixed octic
suffice once the test error is separated from zero.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {ι : Type*} [Fintype ι] {S : Set TrialSpace}
  {K δ e M : ℝ} {P : Prefix} {x : ι → TrialSpace}

theorem rate_mono (η : ℝ) (hδ : 0 ≤ δ) (he : δ ≤ e) : rate η δ ≤ rate η e := by
  by_cases hz : η = 0
  · rw [hz,exceptional_rate hδ,exceptional_rate (hδ.trans he)]
    exact Real.sqrt_le_sqrt he
  rw [rate_formula hz hδ,rate_formula hz (hδ.trans he)]
  exact min_le_min (Real.sqrt_le_sqrt he)
    (div_le_div_of_nonneg_right he (Real.sqrt_nonneg _))

theorem large_rate (hk : 1 ≤ K) (hn : |residue P| ≤ K)
    (hd : 0 < δ) (hs : δ ≤ 1) (he : δ ≤ e) (hm : 0 ≤ M) :
    M ≤ (M/δ*K)*rate (residue P) e := by
  have hh := (rate_covers _ hd.le (scale_bound hk hn hs)).trans
    (mul_le_mul_of_nonneg_left (rate_mono _ hd.le he) (zero_le_one.trans hk))
  rw [mul_assoc]
  exact (div_mul_cancel₀ M hd.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hh (div_nonneg hm hd.le))

theorem uniform_trivial (h : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, dist z (trivialPoint originPrefix) ≤ M := by
  have hc : ContinuousOn (fun z => dist z (trivialPoint originPrefix)) S := by fun_prop
  obtain ⟨M,hM⟩ := h.exists_bound_of_continuousOn hc
  refine ⟨max 0 M,le_max_left ..,fun z hz => ?_⟩
  have hb := hM z hz
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg] at hb
  exact hb.trans (le_max_right ..)

theorem common_trivial {R : Prefix → Prop} (hR : ∀ Q : Prefix, Q.h ≠ 0 → R Q)
    (hm : 0 ≤ M) (h : ∀ i, dist (x i) (trivialPoint originPrefix) ≤ M) :
    commonCost R x ≤ M := by
  let y : ι → TrialSpace := fun _ => trivialPoint originPrefix
  have hy : y ∈ commonImage R ι := ⟨originPrefix,hR _ (by norm_num [originPrefix,Prefix.h]),
    fun _ => trivial_over _⟩
  exact (Metric.infDist_le_dist_of_mem hy).trans ((dist_pi_le_iff hm).mpr h)

end
end StructureCompetition.SignedGluing
