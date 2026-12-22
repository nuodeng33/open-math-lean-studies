module

public import StructureCompetition.Symmetric.LineQuotient
public import StructureCompetition.Presentation

/-!
# An open map from nonzero raw columns to line coordinates

The open subdomain of raw inputs with all columns nonzero retains every
output. Projection onto a nearby line supplies a local section through
each representative. This compares robust loci including zero weights.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

abbrev StoredSlot (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := ℝ × StoredVector 𝕜 n

/-- Absorb the squared column length into the weight. -/
noncomputable def storeLine (x : StoredSlot 𝕜 n) : LineSlot 𝕜 n :=
  (x.1 * vectorMass x.2.1, lineOf x.2)

lemma continuous_storeLine : Continuous (storeLine (𝕜 := 𝕜) (n := n)) :=
  (continuous_fst.mul (continuous_vectorMass.comp continuous_snd.subtypeVal)).prodMk
    (continuous_lineOf.comp continuous_snd)

lemma storeLine_surjective : Function.Surjective (storeLine (𝕜 := 𝕜) (n := n)) := by
  rintro ⟨a,L⟩
  obtain ⟨v,rfl⟩ := lineOf_surjective L
  exact ⟨(a / vectorMass v.1,v),Prod.ext (div_mul_cancel₀ _ (vectorMass_pos v.2).ne') rfl⟩

lemma lineProject_storeLine (x : StoredSlot 𝕜 n) :
    lineProject (storeLine x) = mkAtom x.1 x.2.1 := by
  apply Subtype.ext
  change (x.1 * vectorMass x.2.1) • ((vectorMass x.2.1)⁻¹ • rankOne x.2.1) = _
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ (vectorMass_pos x.2.2).ne',mul_one,mkAtom_coe]

lemma storeLine_trace_zero_iff (x : StoredSlot 𝕜 n) :
    (storeLine x).1 = 0 ↔ x.1 = 0 := by
  simp [storeLine, (vectorMass_pos x.2.2).ne']

/-- Project the given column onto the perturbed line. The fallback value
outside this chart has no effect on the local section. -/
theorem storeLine_section (x : StoredSlot 𝕜 n) :
    ∃ s : LineSlot 𝕜 n → StoredSlot 𝕜 n, s (storeLine x) = x ∧
      ContinuousAt s (storeLine x) ∧ ∀ᶠ y in 𝓝 (storeLine x), storeLine (s y) = y := by
  classical
  let v := fun y : LineSlot 𝕜 n => y.2.1.1.1 *ᵥ x.2.1
  let w : LineSlot 𝕜 n → StoredVector 𝕜 n := fun y =>
    if h : v y ≠ 0 then ⟨v y,h⟩ else x.2
  let s := fun y : LineSlot 𝕜 n => (y.1 / vectorMass (w y).1,w y)
  have hc : Continuous v :=
    continuous_snd.subtypeVal.subtypeVal.subtypeVal.matrix_mulVec continuous_const
  have hv : v (storeLine x) = x.2.1 := lineOf_fixes x.2
  have hn : v (storeLine x) ≠ 0 := hv ▸ x.2.2
  have hw : w (storeLine x) = x.2 := by
    rw [show w (storeLine x) = ⟨_,hn⟩ from dite_eq_left hn]
    exact Subtype.ext hv
  have hf : ∀ᶠ y in 𝓝 (storeLine x), v y ≠ 0 := hc.continuousAt.eventually_ne hn
  have ht : ContinuousAt w (storeLine x) := by
    apply tendsto_subtype_rng.mpr
    rw [hw,← hv]
    exact hc.continuousAt.congr' (hf.mono fun y hy => by simp [w,hy])
  refine ⟨s,?_,?_,?_⟩
  · change ( (storeLine x).1 / vectorMass (w (storeLine x)).1, w (storeLine x)) = x
    rw [hw]
    exact Prod.ext (mul_div_cancel_right₀ x.1 (vectorMass_pos x.2.2).ne') rfl
  · exact (continuous_fst.continuousAt.div₀
      ((continuous_vectorMass.comp continuous_subtypeVal).continuousAt.comp ht)
      (vectorMass_pos (w _).2).ne').prodMk ht
  · filter_upwards [hf] with y hy
    refine Prod.ext (div_mul_cancel₀ _ (vectorMass_pos (w y).2).ne') ?_
    change lineOf (w y) = y.2
    rw [show w y = ⟨_,hy⟩ from dite_eq_left hy]
    exact lineOf_recover hy

theorem storeLine_open : IsOpenMap (storeLine (𝕜 := 𝕜) (n := n)) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hs,hc,he⟩ := storeLine_section x
  have hm : ∀ᶠ y in 𝓝 (storeLine x), s y ∈ U := hc (hU.mem_nhds (hs.symm ▸ hx))
  filter_upwards [hm,he] with y hy h
  exact ⟨s y,hy,h⟩

abbrev StoredRaw (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) := Fin m → StoredSlot 𝕜 n

/-- Inclusion into unrestricted raw parameters. -/
def storedRawVal (P : StoredRaw 𝕜 n m) : Raw 𝕜 n m := fun i => ((P i).1,(P i).2.1)

theorem storedRawVal_range :
    Set.range (storedRawVal (𝕜 := 𝕜) (n := n) (m := m)) = {P | ∀ i, (P i).2 ≠ 0} := by
  ext P
  exact ⟨by rintro ⟨Q,rfl⟩ i; exact (Q i).2.2,fun h =>
    ⟨fun i => ((P i).1,⟨(P i).2,h i⟩),rfl⟩⟩

lemma continuous_storedRawVal : Continuous (storedRawVal (𝕜 := 𝕜) (n := n) (m := m)) :=
  continuous_pi fun i => (continuous_apply i).fst.prodMk (continuous_apply i).snd.subtypeVal

lemma storedRawVal_open : IsOpenMap (storedRawVal (𝕜 := 𝕜) (n := n) (m := m)) := by
  let f : StoredSlot 𝕜 n → ℝ × (Fin n → 𝕜) := Prod.map id Subtype.val
  have hf : IsOpenMap f := IsOpenMap.id.prodMap isOpen_ne.isOpenMap_subtypeVal
  exact IsOpenMap.piMap (f := fun _ : Fin m => f) (fun _ => hf)
    (by rw [cofinite_eq_bot]; simp)

noncomputable def storeLines (P : StoredRaw 𝕜 n m) : LineInput 𝕜 n m :=
  fun i => storeLine (P i)

theorem continuous_storeLines : Continuous (storeLines (𝕜 := 𝕜) (n := n) (m := m)) :=
  continuous_pi fun i => continuous_storeLine.comp (continuous_apply i)

theorem storeLines_surjective :
    Function.Surjective (storeLines (𝕜 := 𝕜) (n := n) (m := m)) :=
  Function.Surjective.piMap (f := fun _ : Fin m => storeLine (𝕜 := 𝕜) (n := n))
    (fun _ => storeLine_surjective)

theorem storeLines_open : IsOpenMap (storeLines (𝕜 := 𝕜) (n := n) (m := m)) :=
  IsOpenMap.piMap (f := fun _ : Fin m => storeLine (𝕜 := 𝕜) (n := n))
    (fun _ => storeLine_open) (Eventually.of_forall fun _ => storeLine_surjective)

theorem lineCollapse_storeLines (P : StoredRaw 𝕜 n m) :
    lineCollapse (storeLines P) = collapse (storedRawVal P) :=
  funext fun i => lineProject_storeLine (P i)

theorem lineMap_storeLines (P : StoredRaw 𝕜 n m) :
    lineMap (storeLines P) = rawMap (storedRawVal P) :=
  congrArg (effMap 𝕜 n m) (lineCollapse_storeLines P)


/-- The projective topology really is the quotient topology of nonzero columns. -/
theorem lineOf_open : IsOpenMap (lineOf (𝕜 := 𝕜) (n := n)) :=
  IsOpenMap.of_comp (f := Prod.snd (α := ℝ)) continuous_snd
    (fun v => ⟨(0,v),rfl⟩) (isOpenMap_snd.comp storeLine_open)

theorem lineOf_quotient : Topology.IsQuotientMap (lineOf (𝕜 := 𝕜) (n := n)) :=
  lineOf_open.isQuotientMap continuous_lineOf lineOf_surjective

theorem storedRaw_range (hn : 0 < n) :
    Set.range (rawMap ∘ storedRawVal (𝕜 := 𝕜) (n := n) (m := m)) =
      Set.range (rawMap (𝕜 := 𝕜) (n := n) (m := m)) := by
  have he : rawMap ∘ storedRawVal (𝕜 := 𝕜) (n := n) (m := m) = lineMap ∘ storeLines :=
    (funext lineMap_storeLines).symm
  rw [he, range_comp_of_surjective _ storeLines_surjective, lineMap_range hn,raw_range]

/-- Restricting to an open domain with unchanged range preserves the relative open locus. -/
private lemma openLocus_comp_same_range {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] (f : B → X) {q : A → B}
    (hc : Continuous q) (ho : IsOpenMap q) (he : Set.range (f ∘ q) = Set.range f) :
    openLocus (f ∘ q) = q ⁻¹' openLocus f := by
  ext x
  simp only [openLocus, Set.mem_preimage, Set.mem_ofPred_eq, IsOpenAtInTarget, he]
  constructor
  · intro h U hU
    have hm := h (q ⁻¹' U) (hc.continuousAt hU)
    rw [Set.image_comp] at hm
    exact mem_of_superset hm (Set.image_mono (Set.image_preimage_subset q U))
  · intro h U hU
    rw [Set.image_comp]
    exact h _ (ho.image_mem_nhds hU)

theorem storeLines_openLocus_iff (hn : 0 < n) (P : StoredRaw 𝕜 n m) :
    storeLines P ∈ openLocus lineMap ↔ storedRawVal P ∈ openLocus rawMap := by
  change P ∈ storeLines ⁻¹' openLocus lineMap ↔ P ∈ storedRawVal ⁻¹' openLocus rawMap
  have he : lineMap ∘ storeLines (𝕜 := 𝕜) (n := n) (m := m) = rawMap ∘ storedRawVal :=
    funext lineMap_storeLines
  rw [← theorem2_openLocus_comp _ continuous_storeLines storeLines_open storeLines_surjective,
    he,openLocus_comp_same_range _ continuous_storedRawVal storedRawVal_open (storedRaw_range hn)]

theorem storeLines_robust_iff (hn : 0 < n) (P : StoredRaw 𝕜 n m) :
    storeLines P ∈ robustLocus lineMap ↔ storedRawVal P ∈ robustLocus rawMap := by
  change P ∈ storeLines ⁻¹' robustLocus lineMap ↔ P ∈ storedRawVal ⁻¹' robustLocus rawMap
  have he : storeLines (𝕜 := 𝕜) (n := n) (m := m) ⁻¹' openLocus lineMap =
      storedRawVal ⁻¹' openLocus rawMap := Set.ext (storeLines_openLocus_iff hn)
  rw [robustLocus, robustLocus, storeLines_open.preimage_interior_eq_interior_preimage
    continuous_storeLines,storedRawVal_open.preimage_interior_eq_interior_preimage
    continuous_storedRawVal,he]

end StructureCompetition.RankOneAtom
