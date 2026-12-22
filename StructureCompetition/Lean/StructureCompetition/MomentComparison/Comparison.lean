module

public import StructureCompetition.MomentComparison.Closed

/-! Second-moment comparison for arbitrary families of admissible operators, including closure. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def within (A : Set (Sym E →ₗ[ℝ] Sym F)) (C : ℝ) : Set (Sym F) :=
  {Y | ∃ (n : ℕ) (Φ : Fin n → Sym E →ₗ[ℝ] Sym F) (Z : Fin n → Sym E),
    (∀ i, Φ i ∈ A) ∧ (∀ i, PSD (Z i)) ∧
    ∑ i, mass (Φ i) * tr (Z i) ≤ C ∧ ∑ i, Φ i (Z i) = Y}

variable {K : Cone E} {L : Cone F} {A : Set (Sym E →ₗ[ℝ] Sym F)} {C : ℝ} {p : F} {Y : Sym F}

def Admissible (K : Cone E) (L : Cone F) (A : Set (Sym E →ₗ[ℝ] Sym F)) : Prop :=
  ∀ Φ ∈ A, Preserves K L Φ

theorem within_bound (h : Admissible K L A) {Q : Op F} (hp : PositiveOn L Q)
    (hn : ‖Q‖ ≤ 1) (hy : Y ∈ within A C) : -(C*K.ratio) ≤ observe Q Y := by
  obtain ⟨n,Φ,Z,ha,hz,hc,rfl⟩ := hy
  rw [map_sum]
  apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hc K.ratio_nonneg))
  rw [Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  convert (h _ (ha i)).lower hp hn (hz i) using 1
  ring

theorem closure_bound (h : Admissible K L A) {Q : Op F} (hp : PositiveOn L Q)
    (hn : ‖Q‖ ≤ 1) (hy : Y ∈ closure (within A C)) : -(C*K.ratio) ≤ observe Q Y := by
  have hs : IsClosed {Z | -(C*K.ratio) ≤ observe Q Z} :=
    isClosed_le continuous_const (observe Q).continuous_of_finiteDimensional
  have hu : within A C ⊆ {Z | -(C*K.ratio) ≤ observe Q Z} := fun _ hz => within_bound h hp hn hz
  exact closure_minimal hu hs hy

theorem comparison (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hy : atom p ∈ closure (within A C)) :
    L.error^2 ≤ C*K.ratio ∧ (L.error^2 ≤ 1/2 → L.ratio ≤ C*K.ratio) := by
  obtain ⟨_,hs,hn,he⟩ := L.scaled_properties hp hw
  constructor
  · have hc := closure_bound h hs hn hy
    rwa [observe_atom,he,neg_le_neg_iff] at hc
  intro hh
  have hc := closure_bound h (L.candidate_dual hp hw).2.1 (L.candidate_norm hp hw hh) hy
  rwa [observe_atom,L.candidate_value hp,neg_le_neg_iff] at hc

theorem comparison_all [Nontrivial F] (h : Admissible K L A)
    (hy : ∀ p : F, ‖p‖ = 1 → atom p ∈ closure (within A C)) :
    L.error^2 ≤ C*K.ratio ∧ (L.error^2 ≤ 1/2 → L.ratio ≤ C*K.ratio) := by
  obtain ⟨p,hp,hw⟩ := L.worst
  exact comparison h hp hw (hy p hp)

theorem qualitative (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hy : atom p ∈ closure (⋃ C, within A C)) (hz : K.error = 0) : L.error = 0 := by
  obtain ⟨_,hs,hn,he⟩ := L.scaled_properties hp hw
  have hu : (⋃ C, within A C) ⊆ {Z | 0 ≤ observe (L.scaled p) Z} := by
    intro Z hZ
    obtain ⟨C,hc⟩ := Set.mem_iUnion.mp hZ
    simpa [Cone.ratio,hz] using within_bound h hs hn hc
  have hc : 0 ≤ observe (L.scaled p) (atom p) :=
    closure_minimal hu (isClosed_le continuous_const
      (observe (L.scaled p)).continuous_of_finiteDimensional) hy
  rw [observe_atom,he] at hc
  nlinarith [L.error_nonneg]

theorem approximate (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hy : Y ∈ closure (within A C)) {ε : ℝ} (heps : nuclear (atom p - Y) ≤ ε) :
    L.error^2 ≤ ε + C*K.ratio := by
  obtain ⟨_,hs,hn,he⟩ := L.scaled_properties hp hw
  have hc := closure_bound h hs hn hy
  have hd := (abs_le.mp ((observe_unit hn _).trans heps)).1
  rw [map_sub,observe_atom,he] at hd
  linarith

lemma Cone.error_le_of_ratio (hC : 1 ≤ C) (h : L.ratio ≤ C*K.ratio) :
    L.error ≤ Real.sqrt C * K.error := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hs : L.error^2 ≤ C*K.error^2 := by
    by_cases he : L.error^2 ≤ K.error^2
    · exact he.trans (le_mul_of_one_le_left (sq_nonneg _) hC)
    rw [← L.ratio_mul,← K.ratio_mul]
    calc
      _ ≤ C*K.ratio * (1-L.error^2) := mul_le_mul_of_nonneg_right h L.denominator_pos.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0 K.ratio_nonneg)
  have hsq : L.error^2 ≤ (Real.sqrt C * K.error)^2 := by
    rwa [mul_pow,Real.sq_sqrt h0]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) K.error_nonneg)

theorem compare_errors (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hy : atom p ∈ closure (within A C)) (hl : L.error^2 ≤ 1/2) (hc : 1 ≤ C) :
    L.error ≤ Real.sqrt C * K.error :=
  Cone.error_le_of_ratio hc ((comparison h hp hw hy).2 hl)

end

end StructureCompetition.MomentComparison
