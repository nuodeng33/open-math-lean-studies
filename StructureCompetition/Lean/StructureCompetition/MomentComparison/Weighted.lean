module

public import StructureCompetition.MomentComparison.Triple

/-! Weighted defects yield a comparison with no restriction on the number or size of summands. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def Controlled (K : Cone E) (L : Cone F) (A : Family E F) :=
  ∀ (Φ : Sym E →ₗ[ℝ] Sym F) (b : ℝ), (Φ,b) ∈ A → Defect K L Φ b

def goodData (A : Family E F) (p : F) (ε C : ℝ) :=
  ∃ Y ∈ dataCone A, nuclear (atom p-Y.1) + Y.2.1 < ε ∧ Y.2.2 ≤ C

def Generates (A : Family E F) (T : Set F) :=
  ∀ p ∈ T, ∀ ε : ℝ, 0 < ε → ∃ C, goodData A p ε C

def Tests (A : Family E F) (T : Set F) (ε C : ℝ) :=
  ∀ p ∈ T, goodData A p ε C

variable {K : Cone E} {L : Cone F} {A : Family E F} {Y : Triple F}
variable {Q : Op F} {p : F} {ε C : ℝ}

lemma Controlled.bounds (h : Controlled K L A) (hY : Y ∈ dataCone A) :
    0 ≤ Y.2.1 ∧ 0 ≤ Y.2.2 := by
  obtain ⟨_,_,Φ,b,w,x,ha,hw,_,_,hb,hc⟩ := reduce_triple hY
  rw [← hb,← hc]
  exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (h _ _ (ha i)).1),
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (mass_nonneg _))⟩

theorem Controlled.trace_le (h : Controlled K L A) (hq : PositiveOn L Q) (hn : ‖Q‖ ≤ 1)
    (hY : Y ∈ dataCone A) :
    -(K.ratio*Y.2.2 + (1+K.ratio)*Y.2.1) ≤ observe Q Y.1 := by
  obtain ⟨_,_,Φ,b,w,x,ha,hw,hx,he,hb,hc⟩ := reduce_triple hY
  rw [← he,← hb,← hc,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  have h' := (h _ _ (ha i)).lower hq hn (x i)
  rw [hx,one_pow,mul_one] at h'
  linarith only [mul_le_mul_of_nonneg_left h' (hw i)]

theorem defect_estimate (h : Controlled K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (ha : goodData A p ε C) :
    L.error^2 ≤ (1+K.ratio)*ε + C*K.ratio := by
  obtain ⟨Z,hZ,he,hc⟩ := ha
  obtain ⟨_,hq,hn,hv⟩ := L.scaled_properties hp hw
  have hi := (abs_le.mp (observe_unit hn (atom p - Z.1))).1
  rw [map_sub,observe_atom,hv] at hi
  have hr := K.ratio_nonneg
  linarith only [hi,h.trace_le hq hn hZ,he,
    mul_le_mul_of_nonneg_left hc hr,mul_le_mul_of_nonneg_left he.le hr,
    mul_nonneg hr (nuclear_nonneg (atom p-Z.1))]

theorem defect_bound (h : Controlled K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (he : 0 < ε) (hc : 1 ≤ C) (ha : goodData A p (ε/2) C) :
    L.error^2 ≤ ε+C*K.ratio := by
  rcases le_total K.ratio 1 with hr|hr
  · have ht := defect_estimate h hp hw ha
    nlinarith only [ht,he,hr]
  have ht := mul_le_mul_of_nonneg_right hc K.ratio_nonneg
  linarith only [hr,he,ht,L.denominator_pos]

end

end StructureCompetition.MomentComparison
