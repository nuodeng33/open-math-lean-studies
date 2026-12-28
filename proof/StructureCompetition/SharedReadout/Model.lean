module

public import StructureCompetition.SharedReadout.Zone

/-!
# Linear readout families

The targets are all unit vectors of W. A fixed menu is a tuple of
subspaces of the ambient Euclidean space, with repetitions allowed.
The pointwise minimum therefore retains arbitrary input-dependent
linear readouts. No basis or program label enters the definition.
See SHARED-READOUT.md, lines 3–22.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout

open Set Real
open scoped RealInnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Submodule ℝ E

abbrev Target (W : Space E) := {x : W // ‖x‖ = 1}

/-- Distance in the ambient norm to the entire readout space. -/
def loss (S : Space E) (x : E) : ℝ := Metric.infDist x (S : Set E)

/-- Pointwise choice from one fixed list. Only positive sizes will be used. -/
def chooseLoss {k : ℕ} (T : Fin k → Space E) (x : E) : ℝ :=
  ⨅ i, loss (T i) x

def worst (W : Space E) {k : ℕ} (T : Fin k → Space E) : ℝ :=
  ⨆ x : Target W, chooseLoss T x.val.val

/-- The infimum over all k-tuples from the prescribed family. -/
def width (W : Space E) (A : Set (Space E)) (k : ℕ) : ℝ :=
  ⨅ T : Fin k → A, worst W (fun i => (T i).val)

/-- The computation can be chosen separately at each target. -/
def adaptive (W : Space E) (A : Set (Space E)) : ℝ :=
  ⨆ x : Target W, ⨅ S : A, loss S.val x.val.val

variable {W S V : Space E} {A B : Set (Space E)} {k : ℕ}

lemma loss_nonneg (S : Space E) (x : E) : 0 ≤ loss S x :=
  Metric.infDist_nonneg

lemma loss_le_dist {x y : E} (h : y ∈ S) : loss S x ≤ dist x y :=
  Metric.infDist_le_dist_of_mem h

lemma loss_le_norm (S : Space E) (x : E) : loss S x ≤ ‖x‖ :=
  (loss_le_dist (S.zero_mem)).trans_eq (dist_zero_right x)

lemma loss_of_mem {x : E} (h : x ∈ S) : loss S x = 0 :=
  Metric.infDist_zero_of_mem h

lemma chooseLoss_nonneg (T : Fin k → Space E) (x : E) : 0 ≤ chooseLoss T x :=
  Real.iInf_nonneg fun _ => loss_nonneg _ _

lemma chooseLoss_le (T : Fin k → Space E) (x : E) (i : Fin k) :
    chooseLoss T x ≤ loss (T i) x :=
  ciInf_le ⟨0,by rintro _ ⟨j,rfl⟩; exact loss_nonneg _ _⟩ i

lemma chooseLoss_le_worst (hk : 0 < k) (T : Fin k → Space E) (x : W) (hx : ‖x‖ = 1) :
    chooseLoss T (x:E) ≤ worst W T := by
  refine le_ciSup (f := fun z : Target W => chooseLoss T z.val.val) ?_ ⟨x,hx⟩
  refine ⟨1,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (chooseLoss_le T _ ⟨0,hk⟩).trans
    ((loss_le_norm _ _).trans_eq y.property)

lemma worst_nonneg (W : Space E) (T : Fin k → Space E) : 0 ≤ worst W T :=
  Real.iSup_nonneg fun _ => chooseLoss_nonneg _ _

lemma worst_le {T : Fin k → Space E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : W, ‖x‖ = 1 → ∃ i, loss (T i) x ≤ r) : worst W T ≤ r := by
  apply Real.iSup_le _ hr
  rintro ⟨x,hx⟩
  obtain ⟨i,hi⟩ := h x hx
  exact (chooseLoss_le _ _ i).trans hi

theorem width_nonneg (W : Space E) (A : Set (Space E)) (k : ℕ) : 0 ≤ width W A k :=
  Real.iInf_nonneg fun _ => worst_nonneg _ _

lemma width_le_worst (W : Space E) (T : Fin k → A) :
    width W A k ≤ worst W (fun i => (T i).val) :=
  ciInf_le ⟨0,by rintro _ ⟨t,rfl⟩; exact worst_nonneg _ _⟩ T

theorem width_le_one (W : Space E) (hA : A.Nonempty) (hk : 0 < k) : width W A k ≤ 1 := by
  obtain ⟨S,hS⟩ := hA
  refine (width_le_worst W (fun _ => (⟨S,hS⟩ : A))).trans (worst_le zero_le_one ?_)
  intro x hx
  exact ⟨⟨0,hk⟩,(loss_le_norm S _).trans_eq hx⟩

theorem width_antitone_family (W : Space E) (k : ℕ) (hA : A.Nonempty) (h : A ⊆ B) :
    width W B k ≤ width W A k := by
  let : Nonempty A := hA.to_subtype
  apply le_ciInf
  intro T
  exact width_le_worst W (fun i => (⟨(T i).val,h (T i).property⟩ : B))

theorem adaptive_zero (h : ∀ x : W, ∃ S ∈ A, (x : E) ∈ S) :
    adaptive W A = 0 := by
  refine le_antisymm (Real.iSup_le ?_ le_rfl)
    (Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => loss_nonneg _ _)
  rintro ⟨x,_⟩
  obtain ⟨S,hS,hx⟩ := h x
  exact ciInf_le_of_le ⟨0,by rintro _ ⟨_,rfl⟩; exact loss_nonneg _ _⟩
    (⟨S,hS⟩ : A) (loss_of_mem hx).le

variable [FiniteDimensional ℝ E]

/-- The restriction of the residual projector I - P_S to W. -/
def residual (W S : Space E) : W →L[ℝ] E :=
  W.subtypeL - S.starProjection.comp W.subtypeL

lemma norm_residual (S : Space E) (x : W) : ‖residual W S x‖ = loss S x := by
  change ‖(x:E) - S.starProjection x‖ = _
  rw [← dist_eq_norm]
  exact S.dist_starProjection_eq_infDist _

lemma loss_le_residual (S : Space E) (x : W) : loss S x ≤ ‖residual W S‖ * ‖x‖ :=
  (norm_residual S x).symm.trans_le ((residual W S).le_opNorm x)

lemma loss_le_residual_unit (S : Space E) {x : W} (hx : ‖x‖ = 1) :
    loss S x ≤ ‖residual W S‖ := by simpa only [hx,mul_one] using loss_le_residual S x

lemma width_one_le_norm (W : Space E) (hS : S ∈ A) :
    width W A 1 ≤ ‖residual W S‖ :=
  (width_le_worst W (fun _ => (⟨S,hS⟩ : A))).trans
    (worst_le (norm_nonneg (residual W S)) fun _ hx => ⟨0,loss_le_residual_unit S hx⟩)

theorem worst_one (W S : Space E) : worst W (fun _ : Fin 1 => S) = ‖residual W S‖ := by
  refine le_antisymm (worst_le (norm_nonneg (residual W S)) fun _ hx =>
    ⟨0,loss_le_residual_unit S hx⟩) ?_
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (worst_nonneg _ _)
  intro x hx
  rw [norm_residual]
  have h := chooseLoss_le_worst (by decide : 0 < 1) (fun _ => S) x hx
  simpa [chooseLoss] using h

theorem width_one_eq (W : Space E) (hA : A.Nonempty) :
    width W A 1 = ⨅ S : A, ‖residual W S.val‖ := by
  let : Nonempty A := hA.to_subtype
  refine le_antisymm (le_ciInf fun S => width_one_le_norm W S.property) (le_ciInf ?_)
  intro T
  have h : (fun i => (T i).val) = (fun _ : Fin 1 => (T 0).val) :=
    funext fun i => congrArg (fun j => (T j).val) (Subsingleton.elim _ _)
  rw [h,worst_one]
  exact ciInf_le ⟨0,by rintro _ ⟨s,rfl⟩; exact norm_nonneg (residual W s.val)⟩ (T 0)

end
end StructureCompetition.SharedReadout
