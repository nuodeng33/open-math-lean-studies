module

public import StructureCompetition.MomentComparison.Balanced

/-! Defective moment transfers, with the defect charged separately to each weight. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {K : Cone E} {L : Cone F} {Φ : Sym E →ₗ[ℝ] Sym F}
variable {Q : Op F} {b : ℝ}

def Defect (K : Cone E) (L : Cone F) (Φ : Sym E →ₗ[ℝ] Sym F) (b : ℝ) :=
  0 ≤ b ∧ ∀ x ∈ K.carrier, L.distance (Φ (atom x)) ≤ b*‖x‖^2

lemma Defect.zero_iff : Defect K L Φ 0 ↔ Preserves K L Φ := by
  rw [preserves_iff]
  constructor
  · intro h x hx
    rw [← L.moments_closed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε he
    have hdist := h.2 x hx
    rw [zero_mul] at hdist
    have hn : ((fun Z => nuclear (Z-Φ (atom x))) '' L.moments).Nonempty :=
      Set.Nonempty.image _ ⟨_,L.moments_zero⟩
    obtain ⟨_,⟨Z,hz,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn (hdist.trans_lt he)
    exact ⟨Z,hz,by rw [dist_comm,dist_eq_norm]; exact (norm_le_nuclear _).trans_lt hlt⟩
  intro h
  refine ⟨le_rfl,fun x hx => ?_⟩
  simpa [nuclear_eq_zero.mpr (rfl : (0 : Sym F) = 0)]
    using L.distance_le (h x hx) (Φ (atom x))

omit [FiniteDimensional ℝ E] in
lemma shifted_quad (M : Op E) (b : ℝ) (x : E) :
    quad (M + b • 1) x = quad M x + b*‖x‖^2 := by
  change ⟪M x + b • x,x⟫ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rfl

lemma Defect.shifted (h : Defect K L Φ b) (hq : PositiveOn L Q) (hn : ‖Q‖ ≤ 1) :
    PositiveOn K ((pull Φ Q : Op E) + b • 1) := by
  intro x hx
  rw [shifted_quad,quad_pull]
  linarith [(L.testing_distance hq hn (Φ (atom x))).trans (h.2 x hx)]

theorem Defect.lower (h : Defect K L Φ b) (hq : PositiveOn L Q) (hn : ‖Q‖ ≤ 1) (x : E) :
    -(K.ratio * mass Φ + (1+K.ratio)*b) * ‖x‖^2 ≤ observe Q (Φ (atom x)) := by
  let M : Op E := pull Φ Q
  have hs : IsSelfAdjoint (M + b • 1) :=
    (Sym.self _).add (IsSelfAdjoint.smul (by rfl) (show IsSelfAdjoint (1 : Op E) from star_one _))
  have hu : Upper (M+b • 1) (mass Φ+b) := by
    intro y
    rw [shifted_quad,add_mul]
    exact add_le_add_left (pull_upper Φ hn y) _
  have he := Cone.lower_quad hs (h.shifted hq hn) (add_nonneg (mass_nonneg _) h.1) hu x
  rw [shifted_quad] at he
  rw [← quad_pull]
  change _ ≤ quad M x
  linarith only [he]

theorem Defect.least_bound [Nontrivial E] (h : Defect K L Φ b) (hq : PositiveOn L Q)
    (hn : ‖Q‖ ≤ 1) :
    -(K.ratio * mass Φ + (1+K.ratio)*b) ≤ least (pull Φ Q : Op E) := by
  obtain ⟨x,hx,he⟩ := least_attained (pull Φ Q : Op E)
  have hi := h.lower hq hn x
  rwa [hx,one_pow,mul_one,← quad_pull,he] at hi

end

end StructureCompetition.MomentComparison
