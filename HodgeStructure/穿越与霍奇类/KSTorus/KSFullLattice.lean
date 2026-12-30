import KSFullComplex

namespace KSTorus
open KSClifford Topology Filter
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N]

theorem localProj : IsLocalHomeomorph (proj (N:=N)) := by
  intro x
  choose p hp ep using fun i => AddCircle.isLocalHomeomorph_coe (1:ℝ) (x i)
  refine ⟨OpenPartialHomeomorph.pi p,?_,?_⟩
  · exact fun i _ => hp i
  · funext y i
    exact congrFun (ep i) (y i)

theorem localLift (x : T N) :
    ∃ e : OpenPartialHomeomorph (T N) (N → ℝ), x ∈ e.source ∧ (⇑e.symm) = proj := by
  obtain ⟨u,rfl⟩ := lift x
  obtain ⟨e,he,k⟩ := localProj u
  exact ⟨e.symm,by rw [k]; exact e.map_source he,k.symm⟩

def realChart (x : T N) := Classical.choose (localLift x)

theorem realSource (x : T N) : x ∈ (realChart x).source :=
  (Classical.choose_spec (localLift x)).1

theorem realInverse (x : T N) : (⇑(realChart x).symm) = proj :=
  (Classical.choose_spec (localLift x)).2

variable [DecidableEq N]

namespace Mark
variable (P : Mark N)

def chart (x : T N) := (realChart x).trans P.home.toOpenPartialHomeomorph

theorem source (x : T N) : x ∈ (P.chart x).source := ⟨realSource _,trivial⟩

def exp : P.Space →+ T N where
  toFun z := proj (P.home.symm z)
  map_zero' := by
    have h : P.home.symm 0 = 0 := by
      have e := P.inverseAddition 0 0
      simpa using e.symm
    rw [h,map_zero]
  map_add' a b := by rw [P.inverseAddition,map_add]

theorem expHome (x : N → ℝ) : P.exp (P.home x) = proj x := by
  change proj (P.home.symm (P.home x)) = _
  rw [P.home.symm_apply_apply]

theorem chartInverse (x : T N) : (⇑(P.chart x).symm) = P.exp := by
  funext z
  change (realChart x).symm (P.home.symm z) = _
  rw [realInverse]
  rfl

theorem expHere (x : T N) : P.exp (P.chart x x) = x := by
  rw [←P.chartInverse x]
  exact (P.chart x).left_inv (P.source x)

theorem transition {x : P.Space} {y : T N} (h : P.exp x ∈ (P.chart y).source) :
    ∀ᶠ z in 𝓝 x, P.chart y (P.exp z) = P.chart y (P.exp x) + (z-x) := by
  let f : P.Space → P.Space := fun z => P.chart y (P.exp x) + (z-x)
  have q : ContinuousAt f x := by unfold f; fun_prop
  have t : f x ∈ (P.chart y).target := by simpa [f] using (P.chart y).map_source h
  filter_upwards [q.preimage_mem_nhds ((P.chart y).open_target.mem_nhds t)] with z hz
  have e := (P.chart y).right_inv (show f z ∈ (P.chart y).target from hz)
  rw [P.chartInverse] at e
  have a : P.exp (P.chart y (P.exp x)) = P.exp x := by
    have u := (P.chart y).left_inv h
    rwa [P.chartInverse] at u
  have b : P.exp (f z) = P.exp z := by unfold f; rw [map_add,a,map_sub,add_sub_cancel]
  rw [b] at e
  exact e

end Mark
end
end KSTorus
