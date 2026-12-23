module

public import StructureCompetition.IsolatedGaps.Interior

/-! Restoring all ordinary coefficients gives an ambient open set of actual promotions. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Topology Filter
open scoped Polynomial
noncomputable section

variable {l : Level} {P : ℝ[X] → Prop} {x : VectorAt l.degree}

lemma normalized_saturate (hp : ∀ p, P p → ∀ a : ℝ, P (C a*p))
    (ht : (make x).coeff l.degree ≠ 0) (hb : betaRow l.degree (make x) ≠ 0)
    (h : P (encode l 1 (localData l x))) : x ∈ saturate l.degree P := by
  have hy := canonical_head (l := l) (leading_degree ht) hb
  rw [localData,hy.encode_decode] at h
  obtain ⟨a,b,r,ha,hr,he⟩ := (related_canonical ht hb).symm
  let Q := canonical l.degree (make x)
  have hd : (C r*Q).natDegree = l.degree := (natDegree_C_mul hr).trans hy.degree
  have hh := l.degree_pos
  refine ⟨C r*Q,hp Q h r,hd,nonzero_lead hd (by omega),a,b,ha,?_⟩
  rw [C_mul_comp]
  change x = coordinates (l.degree+1) (C r * (canonical l.degree (make x)).comp (affine a b))
  rw [← he,read_make]

lemma lift_interior (hp : ∀ p, P p → ∀ a : ℝ, P (C a*p)) {u : Space l}
    (h : ∀ᶠ y in 𝓝 u, P (encode l 1 y)) :
    coordinates (l.degree+1) (encode l 1 u) ∈ interior (saturate l.degree P) := by
  let x := coordinates (l.degree+1) (encode l 1 u)
  have hy := encode_head l 1 u
  have hi : make x = encode l 1 u := make_inv (Nat.lt_succ_of_le hy.degree.le)
  have ht : (make x).coeff l.degree ≠ 0 := by rw [hi,hy.top];exact one_ne_zero
  have hb : betaRow l.degree (make x) ≠ 0 := by rw [hi,fixed_third hy];exact one_ne_zero
  have he : localData l x = u := by rw [localData,hi,fixed_canonical hy,decode_encode]
  rw [← he] at h
  have hn : 0 < l.degree := by have := l.degree_pos;omega
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(localData_cont ht hb).eventually h,(coefficient_cont l.degree).continuousAt.eventually_ne ht,
    (beta_cont hn ht).eventually_ne hb] with y hy' ht' hb'
  exact normalized_saturate hp ht' hb' hy'

theorem full_promotion (σ : Side) (c : ℝ) :
    coordinates 57 (seedQ .seven σ * seedD .seven σ) ∈
      interior (saturate 56 (stepRead .seven σ c)) := by
  have he := lift_interior (l := .eight) (P := stepRead .seven σ c)
    (fun _ h a => step_closed_scale h a) (open_normal_promotion σ c)
  rw [center56,target_encode (by rfl : Level.eight.height = Level.seven.height+3),base_value] at he
  exact he

end

end StructureCompetition.IsolatedGaps
