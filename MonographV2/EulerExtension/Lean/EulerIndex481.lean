import EulerPullback481
import EulerCover481
import EulerSum481

/-! Each contribution below uses the actual derivative of the section in
an ordinary B chart. The coefficient is the image of the signed local
point class in relative twisted cohomology. The formula is independent
of the choice of lifts and fiber coordinates. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory Filter Topology Set
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

def PointIndex (s : RelativeSection) (R : Plane) (a : twisted25) : Prop :=
  s.value R = 0 ∧ ∃ (C : ActualPivotOpenChart R), C.s = .product20 ∧
    ∃ (L : SignModel ≃L[ℝ] SignModel),
      HasFDerivAt (fun u => dualLocalRead C.s (C.P (C.q+u)).val (s.value (C.P (C.q+u))))
        L.toContinuousLinearMap 0 ∧
      ∃ (z : SheetSpace), basePlane z = R ∧ ∃ (hz : z ∉ upperDrop)
        (e : OpenPartialHomeomorph SheetSpace Plane), basePlane = e ∧
        ∃ he : z ∈ (e.trans (pivotHomeo C)).source,
        let v := projectTwisted (extendAt upperDrop 25 z hz
          (signedPoint (e.trans (pivotHomeo C)) z he))
        a = if 0 < LinearMap.det L.toLinearEquiv.toLinearMap then v else -v

theorem index_sign {s : RelativeSection} {R : Plane} {a : twisted25} (h : PointIndex s R a) :
    LocalSign R a := by
  obtain ⟨_,C,_,L,_,z,hr,hz,e,_,he,eq⟩ := h
  refine ⟨z,hr,hz,e.trans (pivotHomeo C),he,?_⟩
  by_cases hv : 0 < LinearMap.det L.toLinearEquiv.toLinearMap
  · exact Or.inl (eq.trans (ite_eq_left hv))
  · exact Or.inr (eq.trans (ite_eq_right hv))

theorem exists_index (s : RelativeSection) (R : Plane) {p : E32}
    (hp : 0 < p (Fin.last 32)) (hi : AlgebraicIndependent ℚ p)
    (hb : certifiedBZero p R) (h0 : s.value R = 0)
    (hf : s.value =ᶠ[𝓝 R] (fun W => collarSection p W.val)) :
    ∃ a, PointIndex s R a := by
  obtain ⟨hfix,u,hu,_⟩ := hb
  let d := transSeamEquiv.trans divisorFullFlat
  obtain ⟨C,hCs,hCf,_,x,_,_,hx,hqx⟩ :=
    bInitial_finite_physical_chart d u hi (by rw [hu]; exact hfix) R hu
  have hD0 : (prefixCoords (transFiniteEquiv (d.symm C.q)).2.1).D0_drop ≠ 0 := by
    rw [hqx,d.symm_apply_apply]
    exact (bActualFiniteSignedDomain_subset _ hx).1
  obtain ⟨L,hL⟩ := bInitialFiniteGermDerivative p hp hi d C hCs hCf hD0 hfix s.value hf
  obtain ⟨z,hz⟩ := basePlane_surjective R
  have hd : z ∉ upperDrop := by
    have h : basePlane z ∉ lowerDrop := by
      rw [hz]
      exact fun hh => s.fixed_nonzero R hh h0
    exact h
  obtain ⟨e,he,hproj⟩ := basePlane_isCoveringMap.isLocalHomeomorph z
  have he' : z ∈ (e.trans (pivotHomeo C)).source := by
    refine ⟨he,?_⟩
    change e z ∈ (pivotHomeo C).source
    rw [←hproj,hz]
    exact pivotHomeo_mem C
  exact ⟨_,h0,C,hCs,L,hL,z,hz,hd,e,hproj,he',rfl⟩

def IndexFamily (s : RelativeSection) (F : Finset Plane) (a : Plane → twisted25) : Prop :=
  ∀ R ∈ F, PointIndex s R (a R)

theorem actual_index_formula :
    ∃ (p : E32) (F : Finset Plane) (s : RelativeSection) (g : twisted25),
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      (∀ R, s.value R = 0 ↔ R ∈ F) ∧ F.card % 2 = OrderedB.N % 2 ∧
      g + g = 0 ∧ (∀ u : twisted25, u = 0 ∨ u = g) ∧
      (∃ a, IndexFamily s F a) ∧
      ∀ a, IndexFamily s F a → (∑ R ∈ F, a R) = OrderedB.N • g := by
  obtain ⟨p,F,g,hp,hi,ho,he,hc,hF,hg,gen,_,hall⟩ := actual_local_count
  obtain ⟨cert,w,cont,perp,fixed,hzero,germ⟩ := hF
  let s : RelativeSection := ⟨w,cont,perp,fun x hx => fixed x hx.2⟩
  refine ⟨p,F,s,g,hp,hi,ho,he,hzero,hc,hg,gen,?_,fun a ha =>
    hall a (fun R hr => index_sign (ha R hr))⟩
  have one (R : Plane) : ∃ v, R ∈ F → PointIndex s R v := by
    by_cases hr : R ∈ F
    · obtain ⟨v,hv⟩ := exists_index s R hp hi (cert R hr) ((hzero R).mpr hr) (germ R hr)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose a ha using one
  exact ⟨a,ha⟩

theorem even_index_and_pullback (h : Even OrderedB.N) :
    (∀ s : RelativeSection, ∀ u : total25, s.pullback u = 0) ∧
    ∃ (p : E32) (F : Finset Plane) (s : RelativeSection),
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      (∀ R, s.value R = 0 ↔ R ∈ F) ∧ (∃ a, IndexFamily s F a) ∧
      ∀ a, IndexFamily s F a → (∑ R ∈ F, a R) = 0 := by
  obtain ⟨p,F,s,g,hp,hi,ho,he,hz,_,hg,_,hex,hcount⟩ := actual_index_formula
  refine ⟨all_relative_classes_vanish h,p,F,s,hp,hi,ho,he,hz,hex,fun a ha => ?_⟩
  rw [hcount a ha,multiples hg,Nat.even_iff.mp h,zero_smul]

#print axioms PointIndex
#print axioms exists_index
#print axioms actual_index_formula
#print axioms even_index_and_pullback
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
