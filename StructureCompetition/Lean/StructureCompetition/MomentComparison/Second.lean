module

public import StructureCompetition.MomentComparison.Gauge

/-! Weighted second moments dominate the outer product of their actual mean. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

lemma quad_add (A B : Sym E) (x : E) :
    quad ((A+B : Sym E) : Op E) x = quad (A : Op E) x + quad (B : Op E) x := by
  simp only [← Cone.observation,map_add]

lemma quad_sub (A B : Sym E) (x : E) :
    quad ((A-B : Sym E) : Op E) x = quad (A : Op E) x - quad (B : Op E) x := by
  simp only [← Cone.observation,map_sub]

variable {ι : Type*} [Fintype ι]

def second (w : ι → ℝ) (u : ι → E) : Sym E := ∑ i, w i • atom (u i)

lemma second_quad (w : ι → ℝ) (u : ι → E) (x : E) :
    quad (second w u : Op E) x = ∑ i, w i * ⟪u i,x⟫^2 := by
  simp only [← Cone.observation,second,map_sum,map_smul,observe_atom,quad_outer,smul_eq_mul,
    real_inner_comm x]

lemma second_trace (w : ι → ℝ) (u : ι → E) :
    tr (second w u) = ∑ i, w i * ‖u i‖^2 := by
  simp only [second,map_sum,map_smul,tr_atom,smul_eq_mul]

lemma square_mean {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (z : ι → ℝ) :
    (∑ i, w i*z i)^2 ≤ ∑ i, w i*(z i)^2 := by
  let b := ∑ i, w i*z i
  have ht : 0 ≤ ∑ i, w i*(z i-b)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have he (i) : w i*(z i-b)^2 = w i*z i^2 - w i*z i*(2*b) + w i*b^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hs] at ht
  change b^2 ≤ _
  change 0 ≤ _ - b*(2*b) + 1*b^2 at ht
  linarith

variable {K : Cone E} {w : ι → ℝ} {u : ι → E} {p : E}

lemma second_mem (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, u i ∈ K.carrier) :
    second w u ∈ K.moments :=
  Conic.sum _ fun i _ => K.moments_scale (K.atom_mem (hu i)) (hw i)

theorem second_dom (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∑ i, w i • u i = p) : PSD (second w u - atom p) := by
  intro x
  rw [quad_sub,second_quad,atom_val,quad_outer,sub_nonneg,← he,sum_inner]
  simp only [real_inner_smul_left]
  exact square_mean hw hs (fun i => ⟪u i,x⟫)

theorem second_known (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ i, u i ∈ K.units) {a : ℝ} (ha : a ≠ 0)
    (he : ∑ i, w i • u i = a⁻¹ • p) :
    let Y := second w (fun i => a • u i)
    Y ∈ K.moments ∧ PSD (Y-atom p) ∧ tr Y = a^2 := by
  refine ⟨second_mem hw (fun i => K.smul a (hu i).1),second_dom hw hs ?_,?_⟩
  · simp_rw [smul_comm (w _) a,← Finset.smul_sum,he,smul_inv_smul₀ ha]
  rw [second_trace]
  simp only [norm_smul,Real.norm_eq_abs,fun i => (hu i).2,mul_one,sq_abs,← Finset.sum_mul,hs,one_mul]

end

end StructureCompetition.MomentComparison
