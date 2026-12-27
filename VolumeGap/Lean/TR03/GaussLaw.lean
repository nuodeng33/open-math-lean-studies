module

public import TR03.Model
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The product law of a standard Gaussian matrix. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- Independent real standard normals indexed by a finite type. -/
def iid (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (iid ι) := by
  unfold iid
  infer_instance

def pack (x : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => x (i,j)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem pack_apply (x : ι × κ → ℝ) (i : ι) (j : κ) : pack x i j = x (i,j) := rfl

omit [Fintype ι] [Fintype κ] in
theorem measurable_pack : Measurable (pack (ι := ι) (κ := κ)) :=
  .of_eval_matrix _ fun i j => measurable_pi_apply (i,j)

/-- A standard real Gaussian matrix. -/
def law (ι κ : Type) [Fintype ι] [Fintype κ] : Measure (Matrix ι κ ℝ) :=
  (iid (ι × κ)).map pack

theorem pack_preserving : MeasurePreserving pack (iid (ι × κ)) (law ι κ) :=
  ⟨measurable_pack,rfl⟩

instance (ι κ : Type) [Fintype ι] [Fintype κ] : IsProbabilityMeasure (law ι κ) := by
  exact (Measure.isProbabilityMeasure_map_iff measurable_pack.aemeasurable).mpr inferInstance

/-- The standard product law is invariant under relabelling. -/
theorem iid_equiv (e : α ≃ ι) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (iid ι) (iid α) := by
  have h := measurePreserving_piCongrLeft (fun _ : α => gaussianReal 0 1) e.symm
  have he : (fun x : ι → ℝ => x ∘ e) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : α => ℝ) e.symm) := by
    funext x i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    change x (e (e.symm j)) = Equiv.piCongrLeft (fun _ : α => ℝ) e.symm x (e.symm j)
    rw [Equiv.piCongrLeft_apply_apply,Equiv.apply_symm_apply]
  rw [he]
  exact h

theorem of_pack {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Matrix ι κ ℝ → Ω}
    (hf : Measurable f) (h : MeasurePreserving (f ∘ pack) (iid (ι × κ)) μ) :
    MeasurePreserving f (law ι κ) μ := by
  exact ⟨hf,by rw [law,Measure.map_map hf measurable_pack];exact h.map_eq⟩

theorem transpose :
    MeasurePreserving (fun G : Matrix ι κ ℝ => Gᵀ) (law ι κ) (law κ ι) := by
  apply of_pack (continuous_id.matrix_transpose.measurable)
  exact pack_preserving.comp (iid_equiv (Equiv.prodComm κ ι))

end TR03.Gauss
