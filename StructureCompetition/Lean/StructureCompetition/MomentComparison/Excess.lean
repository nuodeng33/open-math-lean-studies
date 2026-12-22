module

public import StructureCompetition.MomentComparison.Parts

/-! The exact nuclear excess identity and quantitative cost of the negative part. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Cone

variable (K : Cone E) {p : E} {Z : Sym E}

lemma candidate_trace (p : E) (Y : Sym E) :
    observe (K.candidate p) Y = tr Y - (1+K.ratio) * quad Y p := by
  have h : K.candidate p = (1:ℝ) • (1 : Op E) + (-(1+K.ratio)) • outer p := by
    rw [← K.inverse_radius,inv_pow,K.inrad_sq,one_smul,neg_smul,← sub_eq_add_neg,candidate,one_div]
  rw [h,observe_combination,observe_id,observation,one_mul,neg_mul,sub_eq_add_neg]

theorem excess_identity (hp : ‖p‖ = 1) (Z : Sym E) :
    let A := Z-atom p
    nuclear A - K.ratio = observe (K.candidate p) Z +
      (1+K.ratio) * quad (plus A : Op E) p + observe (1+K.candidate p) (minus A) := by
  let A := Z-atom p
  have h : observe (K.candidate p) (plus A) - observe (K.candidate p) (minus A) =
      observe (K.candidate p) Z + K.ratio := by
    rw [← map_sub,decomposition]
    unfold A
    rw [map_sub,observe_atom,K.candidate_value hp,sub_neg_eq_add]
  rw [candidate_trace _ _ (plus A)] at h
  change nuclear A - K.ratio = _
  rw [nuclear_parts,observe_sum,observe_id]
  linarith only [h]

lemma lower_candidate (hp : ‖p‖ = 1) (hw : K.miss p = K.error) {Y : Sym E}
    (hY : PSD Y) : (1-K.ratio) * tr Y ≤ observe (1+K.candidate p) Y := by
  have hd := K.candidate_dual hp hw
  have hq := hY.lower (lower_quad hd.self hd.2.1 zero_le_one hd.2.2)
  rw [observe_sum,observe_id]
  linarith

theorem excess_lower (hp : ‖p‖ = 1) (hw : K.miss p = K.error) (Z : Sym E) :
    let A := Z-atom p
    observe (K.candidate p) Z + (1+K.ratio)*quad (plus A : Op E) p +
      (1-K.ratio)*tr (minus A) ≤ nuclear A-K.ratio := by
  simpa only [K.excess_identity hp Z] using
    add_le_add_right (K.lower_candidate hp hw (minus_psd (Z-atom p)))
      (observe (K.candidate p) Z + (1+K.ratio)*quad (plus (Z-atom p) : Op E) p)

lemma ratio_lt (h : K.error^2 < 1/2) : K.ratio < 1 := by
  rw [ratio,div_lt_iff₀ K.denominator_pos]
  linarith

theorem excess_control (hp : ‖p‖ = 1) (hw : K.miss p = K.error) (hz : Z ∈ K.moments)
    {ε : ℝ} (he : nuclear (Z-atom p) ≤ K.ratio+ε) (hs : K.error^2 ≤ 1/2) :
    observe (K.candidate p) Z ≤ ε ∧ (1-K.ratio)*tr (minus (Z-atom p)) ≤ ε := by
  have h := K.excess_lower hp hw Z
  have hc := K.positive_iff.mp (K.candidate_dual hp hw).2.1 Z hz
  have h1 := mul_nonneg (add_nonneg zero_le_one K.ratio_nonneg) (plus_psd (Z-atom p) p)
  have h2 := mul_nonneg (sub_nonneg.mpr (K.ratio_le_one hs)) (minus_psd (Z-atom p)).trace
  constructor <;> linarith only [h,he,hc,h1,h2]

theorem optimal_structure (hp : ‖p‖ = 1) (hw : K.miss p = K.error)
    (hz : Z ∈ K.moments) (hs : K.error^2 < 1/2) (he : nuclear (Z-atom p) = K.ratio) :
    PSD (Z-atom p) ∧ tr Z = 1+K.ratio ∧ observe (K.candidate p) Z = 0 ∧
      (Z : Op E) p = p := by
  obtain ⟨h1,h2⟩ := K.excess_control hp hw hz (ε := 0) (by rw [he,add_zero]) hs.le
  have hq := le_antisymm h1 (K.positive_iff.mp (K.candidate_dual hp hw).2.1 Z hz)
  have hm : minus (Z-atom p) = 0 := by
    have hd := minus_psd (Z-atom p)
    apply hd.zero_of_trace
    exact le_antisymm (nonpos_of_mul_nonpos_right h2 (sub_pos.mpr (K.ratio_lt hs))) hd.trace
  have hd : PSD (Z-atom p) := by
    have h := decomposition (Z-atom p)
    rw [hm,sub_zero] at h
    exact h ▸ plus_psd (Z-atom p)
  have ht : tr Z = 1+K.ratio := by
    rw [hd.nuclear_eq,map_sub,tr_atom,hp] at he
    linarith
  refine ⟨hd,ht,hq,?_⟩
  have hzero : quad ((Z-atom p : Sym E) : Op E) p = 0 := by
    rw [K.candidate_trace,ht] at hq
    rw [quad_sub,atom_val,quad_outer,real_inner_self_eq_norm_sq,hp,one_pow,one_pow]
    apply mul_left_cancel₀ (show 1+K.ratio ≠ 0 from
      (add_pos_of_pos_of_nonneg one_pos K.ratio_nonneg).ne')
    linarith
  have h := hd.kills hzero
  change (Z : Op E) p - outer p p = 0 at h
  simpa [outer_apply,hp,sub_eq_zero] using h

end Cone

end

end StructureCompetition.MomentComparison
