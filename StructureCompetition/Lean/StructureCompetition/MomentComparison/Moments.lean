module

public import StructureCompetition.MomentComparison.Reduction

/-! Moment cones and the dual inequality, on admissible outputs and their full symmetric matrix space. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace Cone

variable (K : Cone E)

def moments : Set (Sym E) := Conic fun x : K.carrier => atom x.val

lemma moments_zero : 0 ∈ K.moments := Conic.zero _

lemma moments_add {Z W : Sym E} (hz : Z ∈ K.moments) (hw : W ∈ K.moments) :
    Z+W ∈ K.moments := Conic.add hz hw

lemma moments_scale {Z : Sym E} (hz : Z ∈ K.moments) {a : ℝ} (ha : 0 ≤ a) :
    a • Z ∈ K.moments := Conic.scale hz ha

lemma moments_convex : Convex ℝ K.moments := Conic.convex _

lemma atom_mem {x : E} (hx : x ∈ K.carrier) : atom x ∈ K.moments :=
  Conic.generator (fun x : K.carrier => atom x.val) ⟨_,hx⟩

theorem positive_iff {Q : Op E} : PositiveOn K Q ↔ ∀ Z ∈ K.moments, 0 ≤ observe Q Z := by
  constructor
  · rintro h _ ⟨m,a,w,hw,rfl⟩
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul,smul_eq_mul,observe_atom]
    exact mul_nonneg (hw i) (h _ (a i).property)
  · intro h x hx
    rw [← observe_atom]
    exact h _ (K.atom_mem hx)

lemma observation (x : E) (Z : Sym E) : observe (outer x) Z = quad (Z : Op E) x := by
  rw [← observe_atom (Z : Op E) x,observe_apply,observe_apply,atom_val,
    LinearMap.trace_mul_comm]

theorem moments_psd {Z : Sym E} (hz : Z ∈ K.moments) : PSD Z := by
  intro x
  rw [← observation]
  apply (K.positive_iff.mp ?_) Z hz
  intro y _
  rw [quad_outer]
  exact sq_nonneg _

theorem finite_moments {Z : Sym E} (hz : Z ∈ K.moments) :
    ∃ (n : ℕ) (u : Fin n → E), n ≤ Module.finrank ℝ (Sym E) ∧
    (∀ i, u i ∈ K.carrier) ∧ ∑ i, atom (u i) = Z := by
  obtain ⟨m,a,w,hb,hw,he⟩ := Conic.bounded hz
  refine ⟨m,fun i => Real.sqrt (w i) • (a i).val,hb,fun i => K.smul _ (a i).property,?_⟩
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Subtype.ext
  ext y
  change outer (Real.sqrt (w i) • (a i).val) y = w i • outer (a i).val y
  rw [outer_apply,outer_apply,real_inner_smul_left,smul_smul,smul_smul]
  congr 1
  rw [mul_right_comm,← sq,Real.sq_sqrt (hw i)]

end Cone

def Preserves (K : Cone E) (L : Cone F) (Φ : Sym E →ₗ[ℝ] Sym F) :=
  Set.MapsTo Φ K.moments L.moments

variable {K : Cone E} {L : Cone F} {Φ : Sym E →ₗ[ℝ] Sym F}

theorem preserves_iff : Preserves K L Φ ↔ ∀ x ∈ K.carrier, Φ (atom x) ∈ L.moments :=
  ⟨fun h _ hx => h (K.atom_mem hx),
    fun h _ hz => Conic.of_generators Φ (fun i => h _ i.property) hz⟩

lemma Preserves.pull_positive {Q : Op F} (h : Preserves K L Φ) (hq : PositiveOn L Q) :
    PositiveOn K (pull Φ Q) := by
  intro x hx
  rw [quad_pull]
  exact L.positive_iff.mp hq _ (h (K.atom_mem hx))

theorem Preserves.lower {Q : Op F} (h : Preserves K L Φ) (hq : PositiveOn L Q)
    (h1 : ‖Q‖ ≤ 1) {Z : Sym E} (hz : PSD Z) :
    -(K.ratio * mass Φ)*tr Z ≤ observe Q (Φ Z) := by
  rw [← observe_pull]
  refine hz.lower (Cone.lower_quad (Sym.self _) (h.pull_positive hq) (mass_nonneg Φ) ?_)
  intro z
  exact (Upper.of_norm _ z).trans (mul_le_mul_of_nonneg_right (pull_norm _ h1) (sq_nonneg _))

end

end StructureCompetition.MomentComparison
