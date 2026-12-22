module

public import StructureCompetition.MomentComparison.Uniform

/-! Power transfer from a uniform cost envelope independent of the two unknown errors. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def Envelope (A : Family E F) (T : Set F) (C : ℝ) (a : ℕ) :=
  1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Tests A T ε (C / ε^a)

variable {K : Cone E} {L : Cone F} {A : Family E F} {T : Set F}
variable {p : F} {C ε : ℝ} {a : ℕ}

lemma Envelope.half (h : Envelope A T C a) (he : 0 < ε) (he' : ε ≤ 1) :
    1 ≤ C * 2^a ∧ Tests A T (ε/2) (C * 2^a * ε ^ (-(a:ℝ))) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.1 (one_le_pow₀ (by norm_num)),?_⟩
  have h' := h.2 (ε/2) (by positivity) (by linarith)
  convert h' using 1
  rw [Real.rpow_neg he.le,Real.rpow_natCast,div_pow]
  field_simp

lemma Envelope.compare (h : Envelope A T C a) (hd : Controlled K L A)
    (hp : ‖p‖ = 1) (ht : p ∈ T) (hw : L.miss p = L.error) (he : 0 < ε) (he' : ε ≤ 1) :
    L.error^2 ≤ ε + C * 2^a * ε ^ (-(a:ℝ)) * K.ratio := by
  obtain ⟨hc,hc'⟩ := h.half he he'
  have h0 : 1 ≤ ε ^ (-(a:ℝ)) := by
    rw [Real.rpow_neg he.le,Real.rpow_natCast]
    exact one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ he.le he')
  exact defect_bound hd hp hw he (one_le_mul_of_one_le_of_one_le hc h0) (hc' p ht)

theorem Envelope.transfer (h : Envelope A T C a) (hd : Controlled K L A)
    (hp : ‖p‖ = 1) (ht : p ∈ T) (hw : L.miss p = L.error) (hk : K.error^2 ≤ 1/2) :
    L.error ≤ Real.sqrt (1+C*2^a) * K.ratio^(1/(2+2*(a:ℝ))) :=
  power_estimate (by have := h.1; positivity) (by positivity)
    K.ratio_nonneg (K.ratio_le_one hk) (fun _ => h.compare hd hp ht hw)

theorem Envelope.explicit (h : Envelope A T C a) (hd : Controlled K L A)
    (hp : ‖p‖ = 1) (ht : p ∈ T) (hw : L.miss p = L.error) (hk : K.error^2 ≤ 1/2) :
    L.error ≤ Real.sqrt (1+C*2^a) * (2:ℝ)^(1/(2+2*(a:ℝ))) * K.error^(1/((a:ℝ)+1)) := by
  have hr : K.ratio ≤ 2*K.error^2 := by
    rw [Cone.ratio,div_le_iff₀ K.denominator_pos]
    nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg K.error)]
  let t : ℝ := 1/(2+2*(a:ℝ))
  have ht' : 0 ≤ t := by unfold t; positivity
  refine (h.transfer hd hp ht hw hk).trans ?_
  rw [mul_assoc (Real.sqrt _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have eq : (2:ℝ)*t = 1/((a:ℝ)+1) := by unfold t; field_simp; ring
  exact (Real.rpow_le_rpow K.ratio_nonneg hr ht').trans_eq (by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),← Real.rpow_two,← Real.rpow_mul K.error_nonneg,eq])

end

end StructureCompetition.MomentComparison
