module

public import StructureCompetition.Symmetric.LineSpace

/-!
# Projecting the line incidence space to the effective cone

This is the proper connected-fiber quotient of SYMMETRIC §1. A single
slot has coordinates (signed trace, unoriented line). The incidence
description and the product description are explicitly homeomorphic.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- Signed trace and line, including the line retained at trace zero. -/
abbrev LineSlot (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := ℝ × LineSpace 𝕜 n

noncomputable def lineProject (x : LineSlot 𝕜 n) : RankOneAtom 𝕜 n :=
  smulAtom x.1 x.2.1

lemma continuous_lineProject : Continuous (lineProject (𝕜 := 𝕜) (n := n)) :=
  continuous_smulAtom.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

lemma lineProject_trace (x : LineSlot 𝕜 n) : atomTrace (lineProject x) = x.1 := by
  rw [lineProject, line_trace_smul, x.2.2, mul_one]

lemma lineProject_zero (L : LineSpace 𝕜 n) : lineProject (0,L) = 0 :=
  Subtype.ext (zero_smul ℝ _)

lemma lineProject_zero_iff (x : LineSlot 𝕜 n) : lineProject x = 0 ↔ x.1 = 0 := by
  exact not_iff_not.mp (show lineProject x ≠ 0 ↔ x.1 ≠ 0 by
    rw [← atomTrace_ne_zero_iff, lineProject_trace])

/-- The inverse over a nonzero atom. -/
noncomputable def lineLift (A : RankOneAtom 𝕜 n) (hA : A ≠ 0) : LineSlot 𝕜 n :=
  (atomTrace A, ⟨smulAtom (atomTrace A)⁻¹ A, by
    rw [line_trace_smul, inv_mul_cancel₀ ((atomTrace_ne_zero_iff A).mpr hA)]⟩)

lemma lineProject_lift (A : RankOneAtom 𝕜 n) (hA : A ≠ 0) :
    lineProject (lineLift A hA) = A :=
  Subtype.ext (smul_inv_smul₀ ((atomTrace_ne_zero_iff A).mpr hA) A.1)

lemma lineProject_injective_off_zero {x y : LineSlot 𝕜 n}
    (hx : lineProject x ≠ 0) (he : lineProject x = lineProject y) : x = y := by
  have ht : x.1 = y.1 := by rw [← lineProject_trace, ← lineProject_trace y, he]
  refine Prod.ext ht (Subtype.ext (Subtype.ext ?_))
  have hs : x.1 • x.2.1.1 = y.1 • y.2.1.1 := congrArg Subtype.val he
  rw [← ht] at hs
  exact (smul_right_inj (mt (lineProject_zero_iff x).mpr hx)).mp hs

theorem lineProject_surjective (hn : 0 < n) :
    Function.Surjective (lineProject (𝕜 := 𝕜) (n := n)) := by
  intro A
  by_cases hA : A = 0
  · obtain ⟨L⟩ := line_nonempty 𝕜 hn
    exact ⟨(0,L), (lineProject_zero L).trans hA.symm⟩
  · exact ⟨_, lineProject_lift A hA⟩

/-- Trace recovers the first coordinate. Its composite with projection is
proper because the other factor is compact. -/
theorem lineProject_proper : IsProperMap (lineProject (𝕜 := 𝕜) (n := n)) := by
  let : CompactSpace (LineSpace 𝕜 n) := line_compact
  apply isProperMap_of_comp_of_t2 continuous_lineProject continuous_atomTrace
  rw [show atomTrace ∘ lineProject (𝕜 := 𝕜) (n := n) = Prod.fst from funext lineProject_trace]
  exact isProperMap_fst_of_compactSpace

theorem lineProject_quotient (hn : 0 < n) :
    Topology.IsQuotientMap (lineProject (𝕜 := 𝕜) (n := n)) :=
  lineProject_proper.isClosedMap.isQuotientMap continuous_lineProject (lineProject_surjective hn)

theorem lineProject_fiber_zero :
    lineProject (𝕜 := 𝕜) (n := n) ⁻¹' {0} =
      Prod.mk (0 : ℝ) '' (Set.univ : Set (LineSpace 𝕜 n)) := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, lineProject_zero_iff]
  constructor
  · intro hx; exact ⟨x.2,trivial,Prod.ext hx.symm rfl⟩
  · rintro ⟨L,-,rfl⟩; rfl

theorem lineProject_fiber_nonzero {A : RankOneAtom 𝕜 n} (hA : A ≠ 0) :
    lineProject ⁻¹' {A} = {lineLift A hA} := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact lineProject_injective_off_zero (hx ▸ hA) (hx.trans (lineProject_lift A hA).symm)
  · rintro rfl; exact lineProject_lift A hA

theorem lineProject_fiber_pathConnected (hn : 0 < n) (A : RankOneAtom 𝕜 n) :
    IsPathConnected (lineProject ⁻¹' {A}) := by
  by_cases hA : A = 0
  · rw [hA, lineProject_fiber_zero]
    exact (line_pathConnected hn).image (continuous_const.prodMk continuous_id)
  · rw [lineProject_fiber_nonzero hA]
    exact isPathConnected_singleton _

/-- Closed incidence relation with the actual column image of the atom. -/
def lineIncidence (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Set (LineSpace 𝕜 n × RankOneAtom 𝕜 n) :=
  { x | LinearMap.range x.2.1.1.mulVecLin ≤ LinearMap.range x.1.1.1.1.mulVecLin }

lemma lineProject_incident (x : LineSlot 𝕜 n) :
    (x.2, lineProject x) ∈ lineIncidence 𝕜 n := by
  rintro _ ⟨u,rfl⟩
  refine ⟨(x.1 : 𝕜) • u, ?_⟩
  change x.2.1.1.1 *ᵥ _ = (x.1 • x.2.1.1).1 *ᵥ _
  rw [coe_smul, smul_mulVec, mulVec_smul]

theorem lineIncidence_iff (L : LineSpace 𝕜 n) (A : RankOneAtom 𝕜 n) :
    (L,A) ∈ lineIncidence 𝕜 n ↔ lineProject (atomTrace A,L) = A := by
  constructor
  · intro hi
    by_cases hA : A = 0
    · rw [hA, show atomTrace (0 : RankOneAtom 𝕜 n) = 0 from by simp [atomTrace]]
      exact lineProject_zero L
    let x := lineLift A hA
    obtain ⟨u,hu⟩ := lineOf_surjective x.2
    have hv : u.1 ∈ LinearMap.range A.1.1.mulVecLin := by
      have hf : x.2.1.1.1 *ᵥ u.1 = u.1 := by rw [← hu]; exact lineOf_fixes u
      refine ⟨(((atomTrace A)⁻¹ : ℝ) : 𝕜) • u.1, ?_⟩
      change ((atomTrace A)⁻¹ • A.1).1 *ᵥ u.1 = _ at hf
      rw [coe_smul, smul_mulVec] at hf
      rw [mulVecLin_apply,mulVec_smul,hf]
    obtain ⟨v,hv⟩ := hi hv
    change L.1.1.1 *ᵥ v = u.1 at hv
    have hn : L.1.1.1 *ᵥ v ≠ 0 := by rw [hv]; exact u.2
    have he : L = x.2 := (lineOf_recover hn).symm.trans
      ((congrArg lineOf (Subtype.ext hv)).trans hu)
    rw [he]
    exact lineProject_lift A hA
  · intro he
    exact he ▸ lineProject_incident (atomTrace A,L)


theorem lineIncidence_closed : IsClosed (lineIncidence 𝕜 n) := by
  have he : lineIncidence 𝕜 n =
      {x : LineSpace 𝕜 n × RankOneAtom 𝕜 n | lineProject (atomTrace x.2,x.1) = x.2} :=
    Set.ext fun x => lineIncidence_iff x.1 x.2
  rw [he]
  exact isClosed_eq (continuous_lineProject.comp
    ((continuous_atomTrace.comp continuous_snd).prodMk continuous_fst)) continuous_snd

/-- Product coordinates agree with the subspace topology on the incidence variety. -/
noncomputable def lineIncidenceHomeomorph (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    LineSlot 𝕜 n ≃ₜ lineIncidence 𝕜 n where
  toFun x := ⟨(x.2,lineProject x),lineProject_incident x⟩
  invFun x := (atomTrace x.1.2,x.1.1)
  left_inv x := Prod.ext (lineProject_trace x) rfl
  right_inv x := Subtype.ext (Prod.ext rfl ((lineIncidence_iff x.1.1 x.1.2).mp x.2))
  continuous_toFun := (continuous_snd.prodMk continuous_lineProject).subtype_mk _
  continuous_invFun := (continuous_atomTrace.comp continuous_subtypeVal.snd).prodMk
    continuous_subtypeVal.fst

lemma lineIncidenceHomeomorph_project (x : LineSlot 𝕜 n) :
    (lineIncidenceHomeomorph 𝕜 n x).1.2 = lineProject x := rfl

/-- A second line can always be chosen in dimension at least two. -/
lemma line_ne (hn : 2 ≤ n) (L : LineSpace 𝕜 n) : ∃ M, L ≠ M := by
  obtain ⟨v,rfl⟩ := lineOf_surjective L
  obtain ⟨i,hi⟩ := Function.ne_iff.mp v.2
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  let w : StoredVector 𝕜 n :=
    ⟨Pi.single j 1, by intro h; simpa using congrFun h j⟩
  refine ⟨lineOf w,fun he => ?_⟩
  obtain ⟨c,hc,hw⟩ := (lineOf_eq_iff v w).mp he
  have h := congrFun hw i
  simp [w, hj.symm, hc, show v.1 i ≠ 0 from hi] at h

/-- Every point over the vertex fails pointwise openness. -/
theorem lineProject_inactive_not_open (hn : 2 ≤ n) (L : LineSpace 𝕜 n) :
    ∃ U ∈ 𝓝 ((0 : ℝ),L), lineProject '' U ∉ 𝓝 (lineProject (0,L)) := by
  obtain ⟨M,hm⟩ := line_ne hn L
  let U := {x : LineSlot 𝕜 n | x.2 ≠ M}
  refine ⟨U,continuous_snd.continuousAt.eventually_ne hm,fun h => ?_⟩
  have ht : Tendsto (fun t : ℝ => lineProject (t,M)) (𝓝[>] 0) (𝓝 (lineProject (0,L))) := by
    rw [lineProject_zero, ← lineProject_zero M]
    exact (continuous_lineProject.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  obtain ⟨t,ht0,⟨x,hx,he⟩⟩ := (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧
      lineProject (t,M) ∈ lineProject '' U from
        Eventually.and self_mem_nhdsWithin (ht.eventually h)).exists
  have hz : lineProject (t,M) ≠ 0 := mt (lineProject_zero_iff _).mp ht0.ne'
  exact hx (congrArg Prod.snd (lineProject_injective_off_zero hz he.symm).symm)

theorem lineProject_not_open (hn : 2 ≤ n) :
    ¬ IsOpenMap (lineProject (𝕜 := 𝕜) (n := n)) := by
  obtain ⟨L⟩ := line_nonempty 𝕜 (by omega : 0 < n)
  obtain ⟨_,hu,h⟩ := lineProject_inactive_not_open hn L
  exact fun ho => h (ho.image_mem_nhds hu)

/-- The finite product of line incidence spaces. -/
abbrev LineInput (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) := Fin m → LineSlot 𝕜 n

noncomputable def lineCollapse (x : LineInput 𝕜 n m) : Fin m → RankOneAtom 𝕜 n :=
  fun i => lineProject (x i)

theorem lineCollapse_proper : IsProperMap (lineCollapse (𝕜 := 𝕜) (n := n) (m := m)) :=
  IsProperMap.pi_map (f := fun _ : Fin m => lineProject (𝕜 := 𝕜) (n := n))
    (fun _ => lineProject_proper)

theorem continuous_lineCollapse : Continuous (lineCollapse (𝕜 := 𝕜) (n := n) (m := m)) :=
  lineCollapse_proper.continuous

theorem lineCollapse_surjective (hn : 0 < n) :
    Function.Surjective (lineCollapse (𝕜 := 𝕜) (n := n) (m := m)) := by
  intro A
  choose x hx using fun i => lineProject_surjective hn (A i)
  exact ⟨x,funext hx⟩

theorem lineCollapse_quotient (hn : 0 < n) :
    Topology.IsQuotientMap (lineCollapse (𝕜 := 𝕜) (n := n) (m := m)) :=
  lineCollapse_proper.isClosedMap.isQuotientMap continuous_lineCollapse (lineCollapse_surjective hn)

theorem lineCollapse_fiber (A : Fin m → RankOneAtom 𝕜 n) :
    lineCollapse ⁻¹' {A} = Set.univ.pi (fun i => lineProject ⁻¹' {A i}) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
  exact funext_iff

theorem lineCollapse_fiber_pathConnected (hn : 0 < n) (A : Fin m → RankOneAtom 𝕜 n) :
    IsPathConnected (lineCollapse ⁻¹' {A}) := by
  rw [lineCollapse_fiber]
  exact IsPathConnected.pi fun _ => lineProject_fiber_pathConnected hn _

theorem lineCollapse_fiber_nonzero {A : Fin m → RankOneAtom 𝕜 n} (hA : ∀ i, A i ≠ 0) :
    lineCollapse ⁻¹' {A} = {fun i => lineLift (A i) (hA i)} := by
  ext x
  rw [lineCollapse_fiber]
  simp only [Set.mem_pi, Set.mem_univ, forall_const, lineProject_fiber_nonzero (hA _),
    Set.mem_singleton_iff]
  exact funext_iff.symm

theorem lineCollapse_not_open (hn : 2 ≤ n) (hm : 0 < m) :
    ¬ IsOpenMap (lineCollapse (𝕜 := 𝕜) (n := n) (m := m)) := by
  let i : Fin m := ⟨0,hm⟩
  intro ho
  apply lineProject_not_open (𝕜 := 𝕜) hn
  exact IsOpenMap.of_comp (continuous_apply (A := fun _ : Fin m => LineSlot 𝕜 n) i)
    (fun x => ⟨fun _ => x,rfl⟩) ((isOpenMap_eval i).comp ho)

noncomputable def lineMap (x : LineInput 𝕜 n m) : HermMat 𝕜 n :=
  effMap 𝕜 n m (lineCollapse x)

theorem continuous_lineMap : Continuous (lineMap (𝕜 := 𝕜) (n := n) (m := m)) :=
  (continuous_effMap m).comp continuous_lineCollapse

theorem lineMap_range (hn : 0 < n) :
    Set.range (lineMap (𝕜 := 𝕜) (n := n) (m := m)) = rankLocus 𝕜 n m := by
  change Set.range (effMap 𝕜 n m ∘ lineCollapse) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr (lineCollapse_surjective hn),
    Set.image_univ,range_effMap_eq_rankLocus]

end StructureCompetition.RankOneAtom
