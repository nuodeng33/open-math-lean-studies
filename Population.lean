module

public import Radial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

theorem loss_datum (U : Dict E m) (hl : 0 < lam) :
    Continuous fun y => loss lam y U :=
  (continuous_loss (E := E) (m := m) hl).comp (f := fun y : E => (y, U)) (continuous_id.prodMk continuous_const)

theorem required_open (hl : 0 < lam) (U : Dict E m) (j : Fin m) :
    IsOpen {y | ∀ z, Minimizes lam y U z → 0 < z j} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let b : Code m := fun _ => (‖y‖ + 1) ^ 2 / (2 * lam)
  let K : Set (Code m) := Icc 0 b ∩ {z | z j = 0}
  have hK : IsCompact K :=
    (isCompact_Icc).inter_right (isClosed_eq (continuous_apply j) continuous_const)
  have h : ∀ᶠ x in 𝓝 y, ∀ z ∈ K, loss lam x U < cost lam x U z := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hlt : loss lam y U < cost lam y U z :=
      lt_of_le_of_ne (loss_le hl hz.1.1) (fun he => (hy z ⟨hz.1.1,he.symm⟩).ne' hz.2)
    exact (isOpen_lt ((loss_datum U hl).comp continuous_fst)
      (continuous_cost lam continuous_fst continuous_const continuous_snd)).mem_nhds hlt
  have h' : ∀ᶠ x in 𝓝 y, ‖x‖ < ‖y‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  apply Filter.mem_of_superset (inter_mem h h')
  rintro x ⟨hx,hx'⟩ z ⟨hz,he⟩
  refine lt_of_le_of_ne (hz j) (fun e => ?_)
  refine (hx z ⟨⟨hz, ?_⟩, e.symm⟩).ne he.symm
  intro i
  refine (coord_bound hl hz (he.trans_le (loss_le_zero hl)) i).trans ?_
  exact div_le_div_of_nonneg_right (by change ‖x‖ < ‖y‖ + 1 at hx'; nlinarith [norm_nonneg x]) (by positivity)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

def Moment (μ : Measure E) : Prop := Integrable (fun y => ‖y‖ ^ 2) μ

def objective (lam : ℝ) (μ : Measure E) (U : Dict E m) : ℝ :=
  ∫ y, loss lam y U ∂μ

def benchmark (lam : ℝ) (μ : Measure E) : ℝ := ∫ y, radial lam ‖y‖ ∂μ

def Optimal (lam : ℝ) (μ : Measure E) (U : Dict E m) : Prop :=
  ∀ V : Dict E m, objective lam μ U ≤ objective lam μ V

def Live (lam : ℝ) (μ : Measure E) (U : Dict E m) (j : Fin m) : Prop :=
  ∃ A : Set E, MeasurableSet A ∧ 0 < μ A ∧ ∀ y ∈ A, ∃ z, Minimizes lam y U z ∧ 0 < z j

def Required (lam : ℝ) (μ : Measure E) (U : Dict E m) (j : Fin m) : Prop :=
  ∃ A : Set E, MeasurableSet A ∧ 0 < μ A ∧ ∀ y ∈ A, ∀ z, Minimizes lam y U z → 0 < z j

theorem Required.live (hl : 0 < lam) {j : Fin m} (h : Required lam μ U j) : Live lam μ U j := by
  obtain ⟨A,hA,hp,h⟩ := h
  refine ⟨A,hA,hp,fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := min_exists hl y U
  exact ⟨z,hz,h y hy z hz⟩

theorem integrable_loss (hl : 0 < lam) (hμ : Moment μ) (U : Dict E m) :
    Integrable (fun y => loss lam y U) μ := by
  refine (Integrable.div_const hμ 2).mono' (loss_datum U hl).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg hl)]
  exact loss_le_zero hl

theorem integrable_radial (hl : 0 < lam) (hμ : Moment μ) :
    Integrable (fun y => radial lam ‖y‖) μ := by
  have hc : Continuous fun y : E => radial lam ‖y‖ := by unfold radial; fun_prop
  refine (Integrable.div_const hμ 2).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (radial_nonneg hl)]
  exact sub_le_self _ (by positivity)

theorem continuous_objective (hl : 0 < lam) (hμ : Moment μ) :
    Continuous (objective (m := m) lam μ) := by
  refine continuous_of_dominated (F := fun U : Dict E m => fun y => loss lam y U)
    (fun U => (integrable_loss hl hμ U).aestronglyMeasurable)
    (fun U => Eventually.of_forall fun y => ?_) (Integrable.div_const hμ 2)
    (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg hl)]
    exact loss_le_zero hl
  exact (continuous_loss (E := E) (m := m) hl).comp (f := fun U : Dict E m => (y, U)) (continuous_const.prodMk continuous_id)

theorem optimal_exists [FiniteDimensional ℝ E] [Nonempty (Dir E)] (hl : 0 < lam) (hμ : Moment μ)
    (m : ℕ) : ∃ U : Dict E m, Optimal lam μ U := by
  obtain ⟨U,_,h⟩ := (isCompact_univ (X := Dict E m)).exists_isMinOn univ_nonempty
    (continuous_objective hl hμ).continuousOn
  exact ⟨U, fun V => isMinOn_iff.mp h V (mem_univ V)⟩

theorem benchmark_le (hl : 0 < lam) (hμ : Moment μ) :
    benchmark lam μ ≤ objective lam μ U :=
  integral_mono (integrable_radial hl hμ) (integrable_loss hl hμ U) fun _ => radial_bound hl

theorem benchmark_eq_iff (hl : 0 < lam) (hμ : Moment μ) :
    benchmark lam μ = objective lam μ U ↔
      ∀ᵐ y ∂μ, lam < ‖y‖ → ∃ i, (U i : E) = direction y := by
  rw [benchmark, objective, integral_eq_iff_of_ae_le (integrable_radial hl hμ)
    (integrable_loss hl hμ U) (Eventually.of_forall fun _ => radial_bound hl)]
  exact eventually_congr (Eventually.of_forall fun y => eq_comm.trans (radial_iff hl))

end Dictionary
