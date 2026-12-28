import WeakFiberInjective

/-! Charts of the weak family and the fixed-output level set in the same
physical coordinates. Variation in the two-dimensional factor changes
the weak pencil data themselves. -/
namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

abbrev vertical (r : ℝ) (x : Input) := (fderiv ℝ (output r) x).ker

def PhysicalPatch (Y : ℝ[X]) (r : ℝ) (x : Input) : Prop :=
  Realization Y r x ∧ Function.Surjective (fderiv ℝ (output r) x) ∧
  finrank ℝ (vertical r x) = 2 ∧
  ∃ e : OpenPartialHomeomorph Input (Target × vertical r x),
    x ∈ e.source ∧ e x = (lowTarget Y,0) ∧ (∀ q, (e q).1 = output r q) ∧
    (∀ᶠ q in 𝓝 x, Realization Y r q ↔ (e q).1 = lowTarget Y) ∧
    ∃ U : Set (vertical r x), IsOpen U ∧ 0 ∈ U ∧
      (∀ z ∈ U, (lowTarget Y,z) ∈ e.target ∧ Realization Y r (e.symm (lowTarget Y,z))) ∧
      Set.InjOn (fun z => dataAt r (e.symm (lowTarget Y,z))) U

theorem patch_on_level {Y : ℝ[X]} (hy : centered44 Y) {r : ℝ} (hr : r ≠ 0)
    (z : Target) (hh : (seedPrefix z).h ≠ 0)
    (hg : DifferentiableAt ℝ seedMap z) (hi : (fderiv ℝ seedMap z).IsInvertible)
    (he : Y = dilate r 24 (seedF z) * dilate r 20 (seedG z) + dilate r 44 (seedV 37 z)) :
    PhysicalPatch Y r (liftSeed z) := by
  let x := liftSeed z
  have hv : output r x = lowTarget Y := by
    unfold x
    rw [value_output hr,value_factors,firstAt,secondAt,oldAt,high_lift,low_lift,residue_lift,← he]
  have valid : ∀ᶠ q in 𝓝 x, Realization Y r q ↔ output r q = lowTarget Y :=
    (valid_near (x:=x) hh).mono fun _ hq => realization_iff hy hr hq
  obtain ⟨hs,hd,e,hx,he₀,he₁⟩ := patch_weight (output r) liftSeed z seedMap r hr
    input_dim (smooth_output r).contDiffAt smooth_lift.contDiffAt hg hi (output_lift r)
  have e₀ : e x = (lowTarget Y,0) := he₀.trans (by rw [hv])
  refine ⟨valid.self_of_nhds.mpr hv,hs,hd,e,hx,e₀,he₁,
    valid.mono fun q hq => by rw [he₁]; exact hq,?_⟩
  let g : vertical r x → Target × vertical r x := fun s => (lowTarget Y,s)
  have ht : Tendsto g (𝓝 0) (𝓝 (e x)) := by
    rw [e₀]
    exact (continuous_const.prodMk continuous_id).continuousAt
  have ht' := (e.tendsto_symm hx).comp ht
  have hw : ∀ᶠ s in 𝓝 0, g s ∈ e.target ∧ Realization Y r (e.symm (g s)) := by
    filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source hx)),
      ht'.eventually valid] with s ts vs
    refine ⟨ts,vs.mpr ?_⟩
    change output r (e.symm (g s)) = lowTarget Y
    rw [← he₁,e.right_inv ts]
  let U := {s | g s ∈ e.target ∧ Realization Y r (e.symm (g s))}
  refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hw,
    fun _ h => interior_subset h,?_⟩
  intro a ha b hb eq
  have ea := e.right_inv (show g a ∈ e.target from (interior_subset ha).1)
  have eb := e.right_inv (show g b ∈ e.target from (interior_subset hb).1)
  exact congrArg Prod.snd (ea.symm.trans ((congrArg e (data_injective hr eq)).trans eb))

end
end StructureCompetition.PencilSelection.WeakFiber
