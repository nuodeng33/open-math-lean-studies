module

public import StructureCompetition.Transition45.Transverse

/-! A real analytic map with invertible derivative at every point of an open domain takes that domain to an open set. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {f : X → Y} {A : Set X}

omit [CompleteSpace Y] in
theorem image_open (h : IsOpen A) (ha : ∀ x ∈ A, AnalyticAt ℝ f x)
    (hr : ∀ x ∈ A, (fderiv ℝ f x).IsInvertible) : IsOpen (f '' A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨T,ht⟩ := hr x hx
  have hd := (ha x hx).hasStrictFDerivAt
  rw [←ht] at hd
  rw [←hd.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (h.mem_nhds hx)

variable {W S : P × Shape → Shape} {p : P} {x : Shape} {r : ℝ}
    {V : Set (P × Shape)}

omit [CompleteSpace P] in
theorem inverse_regular {z : P × Shape} (ha : AnalyticAt ℝ W (z.1,S z))
    (hb : AnalyticAt ℝ S z) (hr : ∀ᶠ y in 𝓝 z, W (y.1,S y) = y.2) :
    Regular S z := by
  let L := fderiv ℝ S z ∘L ContinuousLinearMap.inr ℝ P Shape
  have inj : Function.Injective L.toLinearMap := by
    intro u v he
    have eu := section_derivative ha hb rfl hr u
    have ev := section_derivative ha hb rfl hr v
    change fderiv ℝ S z (0,u) = fderiv ℝ S z (0,v) at he
    rw [he] at eu
    exact eu.symm.trans ev
  have surj := LinearMap.injective_iff_surjective.mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj),rfl⟩

omit [CompleteSpace P] in
theorem slice_open {p : P} {A : Set Shape} (h : IsOpen A) (ha : ∀ a ∈ A, AnalyticAt ℝ S (p,a))
    (hr : ∀ a ∈ A, Regular S (p,a)) : IsOpen ((fun a => S (p,a)) '' A) := by
  refine image_open h (fun a ea => (ha a ea).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) ?_
  intro a ea
  rw [partial_at (ha a ea)]
  exact hr a ea

end
end StructureCompetition.Transition45
