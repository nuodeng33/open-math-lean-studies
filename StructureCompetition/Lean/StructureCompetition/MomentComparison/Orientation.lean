module

public import StructureCompetition.MomentComparison.Excess

/-! Oriented contacts and finite decompositions of arbitrary optimal matrices. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Cone

variable (K : Cone E) {p v x : E}

def Contact (p v : E) : Prop := v ∈ K.units ∧ ⟪p,v⟫ = K.inrad

def Mixed (p : E) (Z : Sym E) : Prop :=
  ∃ (n : ℕ) (v : Fin n → E) (w : Fin n → ℝ), (∀ i, K.Contact p (v i)) ∧
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = K.inrad • p ∧
    second w v = K.inrad^2 • Z

lemma orient (hw : K.miss p = K.error) (hv : K.Near p v) :
    ∃ u, K.Contact p u ∧ atom v = atom u := by
  have he : ⟪p,v⟫^2 = K.inrad^2 := by rw [K.inrad_sq,← hw]; linarith [hv.2.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨v,⟨⟨hv.1,hv.2.1⟩,h⟩,rfl⟩
  refine ⟨-v,⟨K.negative ⟨hv.1,hv.2.1⟩,by rw [inner_neg_right,h,neg_neg]⟩,?_⟩
  simpa only [neg_one_smul,neg_sq,one_pow,one_smul] using (atom_scale v (-1)).symm

theorem orient_zero (hp : ‖p‖ = 1) (hw : K.miss p = K.error) (hx : x ∈ K.carrier)
    (he : quad (K.candidate p) x = 0) :
    ∃ u, K.Contact p u ∧ atom x = ‖x‖^2 • atom u := by
  by_cases h : x = 0
  · obtain ⟨z,hz⟩ := K.nearest hp
    obtain ⟨u,hu,_⟩ := K.orient hw hz
    exact ⟨u,hu,by simp [h]⟩
  have hz : quad (K.candidate p) (NormedSpace.normalize x) = 0 := by
    rw [quad_normalize] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hn := (Cone.candidate_zero_iff hw (show NormedSpace.normalize x ∈ K.carrier from
    K.smul _ hx) (NormedSpace.norm_normalize h)).mp hz
  obtain ⟨u,hu,hue⟩ := K.orient hw hn
  refine ⟨u,hu,?_⟩
  rw [← hue,← atom_scale,NormedSpace.norm_smul_normalize]

lemma second_action {n : ℕ} {v : Fin n → E} (hv : ∀ i, K.Contact p (v i))
    (w : Fin n → ℝ) : action p (second w v) = K.inrad • ∑ i, w i • v i := by
  rw [second,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,action_atom,real_inner_comm p (v i),(hv i).2,smul_comm]

lemma mixed_of_data {n : ℕ} {v : Fin n → E} {Z : Sym E} (w : Fin n → ℝ)
    (hv : ∀ i, K.Contact p (v i)) (hw : ∀ i, 0 ≤ w i)
    (ht : tr Z = 1+K.ratio) (hp : (Z : Op E) p = p) (he : second w v = Z) :
    K.Mixed p Z := by
  let a := K.inrad^2
  have hZ : second (fun i => a*w i) v = a • Z := by
    rw [← he,second,second,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  refine ⟨n,v,fun i => a*w i,hv,fun i => mul_nonneg (sq_nonneg _) (hw i),?_,?_,hZ⟩
  · have h := congrArg tr hZ
    rw [map_smul,ht,← K.inverse_radius,smul_eq_mul,← mul_pow,mul_inv_cancel₀ K.inrad_pos.ne',
      one_pow,second_trace] at h
    simpa only [fun i => (hv i).1.2,one_pow,mul_one] using h
  · have h := congrArg (action p) hZ
    rw [K.second_action hv,map_smul,action_apply Z,hp] at h
    change K.inrad • (∑ i, (a*w i) • v i) = K.inrad^2 • p at h
    rw [sq, mul_smul] at h
    exact (smul_right_inj K.inrad_pos.ne').mp h

end Cone

end

end StructureCompetition.MomentComparison
