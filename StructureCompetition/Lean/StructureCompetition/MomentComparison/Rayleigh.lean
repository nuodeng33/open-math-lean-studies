module

public import StructureCompetition.MomentComparison.Directions

/-! Rayleigh minima and eigenvector equality, expressed in the underlying Euclidean space. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

def quad (Q : Op E) (x : E) : ℝ := ⟪Q x,x⟫

def least (Q : Op E) : ℝ := sInf (quad Q '' sphere 0 1)
def greatest (Q : Op E) : ℝ := sSup (quad Q '' sphere 0 1)

variable {x y : E} {Q : Op E}

lemma quad_continuous (Q : Op E) : Continuous (quad Q) :=
  Q.continuous.inner continuous_id

lemma quad_smul (Q : Op E) (t : ℝ) (x : E) : quad Q (t • x) = t^2 * quad Q x := by
  rw [quad,quad,map_smul,real_inner_smul_left,real_inner_smul_right,pow_two,mul_assoc]

lemma quad_normalize (Q : Op E) (x : E) : quad Q x = ‖x‖^2 * quad Q (NormedSpace.normalize x) := by
  rw [← quad_smul,NormedSpace.norm_smul_normalize]

lemma quad_norm (Q : Op E) (x : E) : |quad Q x| ≤ ‖Q‖ * ‖x‖^2 := by
  rw [quad,sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (Q.le_opNorm x) (norm_nonneg _))

variable [FiniteDimensional ℝ E]

theorem least_le (Q : Op E) (hx : ‖x‖ = 1) : least Q ≤ quad Q x :=
  csInf_le ((isCompact_sphere 0 1).image (quad_continuous Q)).bddBelow
    ⟨_,by simpa [mem_sphere] using hx,rfl⟩

theorem le_greatest (Q : Op E) (hx : ‖x‖ = 1) : quad Q x ≤ greatest Q :=
  le_csSup ((isCompact_sphere 0 1).image (quad_continuous Q)).bddAbove
    ⟨_,by simpa [mem_sphere] using hx,rfl⟩

theorem least_attained [Nontrivial E] (Q : Op E) : ∃ x, ‖x‖ = 1 ∧ quad Q x = least Q := by
  have ne : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,h⟩ := (isCompact_sphere _ _).exists_isMinOn ne (quad_continuous Q).continuousOn
  have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  refine ⟨x,hn,le_antisymm (le_csInf (ne.image _) ?_) (least_le Q hn)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h hz

theorem spectral_bounds (Q : Op E) (x : E) :
    least Q * ‖x‖^2 ≤ quad Q x ∧ quad Q x ≤ greatest Q * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx,quad]
  rw [quad_normalize Q x,mul_comm _ (quad Q _)]
  have hn := NormedSpace.norm_normalize hx
  exact ⟨mul_le_mul_of_nonneg_right (least_le Q hn) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (le_greatest Q hn) (sq_nonneg _)⟩

theorem eigen_at_min (hs : IsSelfAdjoint Q) (hx : ‖x‖ = 1)
    (h : ∀ z, ‖z‖ = 1 → quad Q x ≤ quad Q z) : Q x = quad Q x • x := by
  have hm : IsMinOn Q.reApplyInnerSelf (sphere (0:E) ‖x‖) x := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa [mem_sphere,hx] using hz
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply,quad] using h z hz'
  have eq := hs.eq_smul_self_of_isLocalExtrOn_real (Or.inl hm.isLocalMinOn)
  simpa [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    hx,quad] using eq

theorem eigen_least (hs : IsSelfAdjoint Q) (hx : ‖x‖ = 1) (he : quad Q x = least Q) :
    Q x = least Q • x := by
  rw [← he]
  exact eigen_at_min hs hx (fun _ h => he.trans_le (least_le Q h))

theorem op_le {b : ℝ} (hs : IsSelfAdjoint Q) (hb : 0 ≤ b)
    (h : ∀ x, |quad Q x| ≤ b * ‖x‖^2) : ‖Q‖ ≤ b := by
  rw [Q.norm_eq_iSup_rayleighQuotient hs.isSymmetric]
  apply ciSup_le
  intro x
  by_cases he : x = 0
  · simpa [he] using hb
  rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real,abs_div,abs_of_nonneg (sq_nonneg ‖x‖)]
  exact (div_le_iff₀ (by positivity)).mpr (h x)

end

end StructureCompetition.MomentComparison
