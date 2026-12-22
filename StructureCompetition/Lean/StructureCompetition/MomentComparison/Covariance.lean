module

public import StructureCompetition.MomentComparison.Mixed

/-! Exact centered covariance of an oriented contact decomposition. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem quad_ext {A B : Sym E} (h : ∀ x, quad (A : Op E) x = quad (B : Op E) x) : A = B := by
  have hz : ((↑(A-B : Sym E) : Op E) : E →ₗ[ℝ] E) = 0 := by
    apply (Sym.self (A-B)).isSymmetric.inner_map_self_eq_zero.mp
    intro x
    exact (quad_sub A B x).trans (sub_eq_zero.mpr (h x))
  apply sub_eq_zero.mp
  apply Subtype.ext
  ext x
  exact DFunLike.congr_fun hz x

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {u : ι → E} {a : E}

theorem centered (hs : ∑ i, w i = 1) (he : ∑ i, w i • u i = a) :
    second w (fun i => u i - a) = second w u - atom a := by
  apply quad_ext
  intro x
  rw [quad_sub,second_quad,second_quad,atom_val,quad_outer]
  have ht : ∑ i, w i * ⟪u i,x⟫ = ⟪a,x⟫ := by rw [← he,sum_inner]; simp only [real_inner_smul_left]
  have e (i) : w i * ⟪u i - a,x⟫^2 =
      w i * ⟪u i,x⟫^2 - w i * ⟪u i,x⟫ * (2*⟪a,x⟫) + w i*⟪a,x⟫^2 := by
    rw [inner_sub_left]
    ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hs,ht]
  ring

lemma second_scale (b : ℝ) (w : ι → ℝ) (u : ι → E) :
    second w (fun i => b • u i) = b^2 • second w u := by
  rw [second,second,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_scale,smul_comm]

namespace Cone

variable {K : Cone E} {p : E} {Z : Sym E}

def BalancedCovariance (K : Cone E) (p : E) (A : Sym E) :=
  ∃ (n : ℕ) (v : Fin n → E) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∑ i, w i • v i = 0 ∧ (∀ i, ‖v i‖ = 1 ∧ ⟪p,v i⟫ = 0 ∧
    K.Contact p (K.inrad • p + K.error • v i)) ∧ A = K.ratio • second w v

omit [FiniteDimensional ℝ E] in
lemma balance_shift (hs : ∑ i, w i = 1) (he : ∑ i, w i • u i = a) :
    ∑ i, w i • (u i - a) = 0 := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,he,hs,one_smul,sub_self]

lemma shift_covariance (hs : ∑ i, w i = 1)
    (hm : ∑ i, w i • u i = K.inrad • p) (v : ι → E)
    (hv : ∀ i, u i - K.inrad • p = K.error • v i) :
    second w u = K.inrad^2 • Z ↔ Z-atom p = K.ratio • second w v := by
  have h := centered hs hm
  simp_rw [hv,second_scale,atom_scale] at h
  have hr : K.inrad^2 * K.ratio = K.error^2 := by rw [inrad_sq,mul_comm,K.ratio_mul]
  constructor
  · intro he
    apply (smul_right_inj (pow_ne_zero 2 K.inrad_pos.ne')).mp
    rw [smul_sub,smul_smul,hr,h,he]
  · intro he
    have ht := congrArg (fun A : Sym E => K.inrad^2 • A) he
    rw [smul_sub,smul_smul,hr,h] at ht
    exact (sub_left_inj.mp ht).symm

end Cone

end

end StructureCompetition.MomentComparison
