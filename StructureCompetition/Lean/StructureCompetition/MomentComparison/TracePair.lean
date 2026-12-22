module

public import StructureCompetition.MomentComparison.Contacts

/-! Finite-dimensional symmetric matrices and their trace dual. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem Cone.dual_compact (K : Cone E) : IsCompact {Q | Dual K Q} := by
  apply (isCompact_closedBall (0 : Op E) (max K.ratio 1)).of_isClosed_subset
  · have hs : IsClosed {Q : Op E | (Q : E →ₗ[ℝ] E).IsSymmetric} := by
      simp_rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      exact isClosed_eq continuous_star continuous_id
    change IsClosed ({Q : Op E | (Q : E →ₗ[ℝ] E).IsSymmetric} ∩
      ({Q | PositiveOn K Q} ∩ {Q | Upper Q 1}))
    refine hs.inter (IsClosed.inter ?_ ?_)
    · change IsClosed {Q : Op E | ∀ x ∈ K.carrier, 0 ≤ quad Q x}
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by unfold quad; fun_prop)
    · change IsClosed {Q : Op E | ∀ x, quad Q x ≤ 1*‖x‖^2}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (by unfold quad; fun_prop) continuous_const
  · intro Q hQ
    simpa [mem_closedBall] using K.dual_op_le hQ

def symmetricSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Submodule ℝ (Op E) where
  carrier := {Q | IsSelfAdjoint Q}
  add_mem' := fun ha hb => IsSelfAdjoint.add ha hb
  zero_mem' := star_zero _
  smul_mem' := fun _ _ h => IsSelfAdjoint.smul (by rfl) h

abbrev Sym (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := ↥(symmetricSpace E)

lemma Sym.self (Q : Sym E) : IsSelfAdjoint (Q : Op E) := Q.property

/-- The actual operator trace, restricted to symmetric operators. -/
def tr : Sym E →ₗ[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).comp (symmetricSpace E).subtype

def atom (x : E) : Sym E := ⟨outer x,outer_self x⟩

@[simp] lemma atom_val (x : E) : (atom x : Op E) = outer x := rfl

def observe (Q : Op E) : Sym E →ₗ[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (LinearMap.mul ℝ (Module.End ℝ E) (Q : E →ₗ[ℝ] E))).comp
    ((ContinuousLinearMap.coeLM ℝ).comp (symmetricSpace E).subtype)

lemma observe_apply (Q : Op E) (Z : Sym E) :
    observe Q Z = LinearMap.trace ℝ E ((Q : E →ₗ[ℝ] E) * ((Z : Op E) : E →ₗ[ℝ] E)) := rfl

lemma observe_atom (Q : Op E) (x : E) : observe Q (atom x) = quad Q x := by
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ x : E →L[ℝ] ℝ)
  have he : (Q : E →ₗ[ℝ] E) * (outer x : E →ₗ[ℝ] E) = f.smulRight (Q x) := by
    ext y
    change Q (outer x y) = ⟪x,y⟫ • Q x
    rw [outer_apply,map_smul]
  rw [observe_apply,atom_val,he,LinearMap.trace_smulRight]
  exact real_inner_comm _ _

lemma observe_id (Z : Sym E) : observe 1 Z = tr Z := by
  rw [observe_apply]
  change LinearMap.trace ℝ E ((1 : Module.End ℝ E) * _) = _
  rw [one_mul]
  rfl

@[simp] lemma tr_atom (x : E) : tr (atom x) = ‖x‖^2 := by
  rw [← observe_id,observe_atom]
  exact real_inner_self_eq_norm_sq _

def tracePair : Sym E →ₗ[ℝ] Sym E →ₗ[ℝ] ℝ where
  toFun Q := observe Q
  map_add' P Q := by
    ext Z
    change observe ((P : Op E) + (Q : Op E)) Z = observe P Z + observe Q Z
    rw [observe_apply,observe_apply,observe_apply]
    change LinearMap.trace ℝ E ((((P : Op E) : Module.End ℝ E) + ((Q : Op E) : Module.End ℝ E)) * _) = _
    rw [add_mul,map_add]
  map_smul' a Q := by
    ext Z
    change observe (a • (Q : Op E)) Z = a • observe Q Z
    rw [observe_apply,observe_apply]
    change LinearMap.trace ℝ E ((a • ((Q : Op E) : Module.End ℝ E)) * _) = _
    rw [smul_mul_assoc,map_smul]

lemma tracePair_inj : Function.Injective (tracePair (E := E)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro Q h
  have he : ((Q : Op E) : E →ₗ[ℝ] E) = 0 := by
    apply (Sym.self Q).isSymmetric.inner_map_self_eq_zero.mp
    intro x
    change quad Q x = 0
    rw [← observe_atom]
    exact DFunLike.congr_fun h (atom x)
  apply Subtype.ext
  ext x
  exact DFunLike.congr_fun he x

def traceEquiv : Sym E ≃ₗ[ℝ] (Sym E →ₗ[ℝ] ℝ) :=
  LinearEquiv.ofInjectiveOfFinrankEq tracePair tracePair_inj (finrank_linearMap_self _ _ _).symm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def pull (Φ : Sym E →ₗ[ℝ] Sym F) (Q : Op F) : Sym E := traceEquiv.symm ((observe Q).comp Φ)

lemma observe_pull (Φ : Sym E →ₗ[ℝ] Sym F) (Q : Op F) (Z : Sym E) :
    observe (pull Φ Q) Z = observe Q (Φ Z) :=
  DFunLike.congr_fun (traceEquiv.apply_symm_apply ((observe Q).comp Φ)) Z

lemma quad_pull (Φ : Sym E →ₗ[ℝ] Sym F) (Q : Op F) (x : E) :
    quad (pull Φ Q) x = observe Q (Φ (atom x)) := by rw [← observe_atom,observe_pull]

end

end StructureCompetition.MomentComparison
