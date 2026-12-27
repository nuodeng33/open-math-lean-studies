module

public import StructureCompetition.IsolatedGaps.Operands

/-! Free scaling of old readouts and normalization of a new product after possible cancellation. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {P : Prefix} {B : Reg} {p q Y Z : ℝ[X]} {h a n : ℕ}

lemma high_output (hb : bounded B a) (hz : Z ∈ augment B p) (hd : a < Z.natDegree) :
    Z.natDegree = p.natDegree := by
  by_cases hp : a < p.natDegree
  · exact (high_augment hb hp hz).resolve_left (above_bound hb hd)
  exact False.elim (hd.not_ge (bounded_augment hb (le_of_not_gt hp) _ hz))

lemma rescale_top (hb : bounded B a) (hp : p ∈ augment B Y) (hd : a < p.natDegree) :
    ∃ u ∈ B, ∃ t : ℝ, t ≠ 0 ∧ p = C t * (Y+u) := by
  obtain ⟨w,hw,t,rfl⟩ := mem_augment.mp hp
  have ht : t ≠ 0 := by
    intro he
    rw [he,zero_smul,add_zero] at hd
    exact hd.not_ge (hb _ hw)
  refine ⟨t⁻¹ • w,B.smul_mem _ hw,t,ht,?_⟩
  rw [← smul_eq_C_mul,smul_add,smul_inv_smul₀ ht,add_comm]

lemma add_block (hy : MonicBlock h Y) (hp : p ∈ alignedRows a 0) (ha : a < h) :
    MonicBlock h (Y+p) := by
  refine ⟨(alignedRows h 0).add_mem hy.1 (aligned_mono ha hp),?_⟩
  rw [coeff_add,hy.2,coeff_eq_zero_of_natDegree_lt
    ((aligned_bound a 0 _ hp).trans_lt (by omega : 4*a < 4*h)),add_zero]

lemma add_short (hy : MonicBlock h Y) (hp : p.natDegree < 4*h-1) :
    MonicBlock h (Y+p) := by
  refine ⟨(alignedRows h 0).add_mem hy.1 (low_aligned hp),?_⟩
  rw [coeff_add,hy.2,coeff_eq_zero_of_natDegree_lt (show p.natDegree < 4*h by omega),add_zero]

lemma high_span (B : Reg) {t : ℝ} (ht : t ≠ 0) (p : ℝ[X]) :
    augment B (C t*p) = augment B p := by
  rw [augment,augment,← smul_eq_C_mul,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht)]

theorem Base.factor (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ augment B Y) (hq : q ∈ augment B Y)
    (hd : p.natDegree = 4*h) (he : q.natDegree = 12) :
    ∃ u ∈ B, ∃ v ∈ P.U,
      augment (augment B Y) (p*q) = augment (augment B Y) ((Y+u)*(P.T+v)) := by
  have hh := r.steps
  obtain ⟨u,hu,t,ht,ep⟩ := rescale_top r.bound hp (by omega)
  obtain ⟨v,hv,s,hs,eq⟩ := rescale_top (bounded_U P) (r.space_twelve hy hq he) (by omega)
  refine ⟨u,hu,v,hv,?_⟩
  rw [ep,eq,mul_mul_mul_comm,← map_mul,high_span _ (mul_ne_zero ht hs)]

lemma top_difference (hb : bounded B a) (hd : a < n) (hz : Z ∈ augment B p)
    (ht : Z.coeff n = 1) (hc : p.coeff n = 1) : Z-p ∈ B := by
  obtain ⟨x,hx,t,rfl⟩ := mem_augment.mp hz
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((hb _ hx).trans_lt hd),
    smul_eq_C_mul,coeff_C_mul,hc,mul_one,zero_add] at ht
  rw [ht,one_smul,add_sub_cancel_right]
  exact hx

lemma readout_state (hb : bounded B a) (hz : Z ∈ augment B p) (hd : a < Z.natDegree) :
    augment B p = augment B Z := by
  obtain ⟨u,hu,t,ht,he⟩ := rescale_top hb hz hd
  rw [he,high_span _ ht]
  exact (augment_eq (V := B) (p := p+u) (q := p) (by simpa using hu)).symm

end

end StructureCompetition.IsolatedGaps
