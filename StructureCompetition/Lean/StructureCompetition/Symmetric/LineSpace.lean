module

public import StructureCompetition.Symmetric.FramePaths
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Unoriented real or complex lines

A line is represented by its Hermitian orthogonal projection of trace one.
The projection of a nonzero vector is unchanged precisely under nonzero
scalar multiples. Its range is the span of that vector.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- The projective space of one-dimensional subspaces in projection coordinates. -/
abbrev LineSpace (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  { A : RankOneAtom 𝕜 n // atomTrace A = 1 }

/-- A raw column that can store a direction even at zero weight. -/
abbrev StoredVector (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  { v : Fin n → 𝕜 // v ≠ 0 }

/-- Squared Euclidean length, expressed in the ordinary product coordinates. -/
noncomputable def vectorMass (v : Fin n → 𝕜) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma continuous_vectorMass : Continuous (vectorMass (𝕜 := 𝕜) (n := n)) := by
  unfold vectorMass
  fun_prop

lemma vectorMass_pos {v : Fin n → 𝕜} (hv : v ≠ 0) : 0 < vectorMass v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
    pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma vectorMass_coe (v : Fin n → 𝕜) :
    (vectorMass v : 𝕜) = star v ⬝ᵥ v := by
  simp [vectorMass, dotProduct, RCLike.star_def, RCLike.conj_mul]

lemma line_trace_smul (s : ℝ) (A : RankOneAtom 𝕜 n) :
    atomTrace (smulAtom s A) = s * atomTrace A := by
  unfold atomTrace smulAtom
  rw [coe_smul, Matrix.trace_smul, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]

lemma line_trace_mkAtom (s : ℝ) (v : Fin n → 𝕜) :
    atomTrace (mkAtom s v) = s * vectorMass v := by
  unfold atomTrace
  rw [mkAtom_coe, coe_smul, Matrix.trace_smul, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul,
    RCLike.smul_re, re_trace_rankOne]
  rfl

/-- Orthogonal projection onto the column's line. -/
noncomputable def lineOf (v : StoredVector 𝕜 n) : LineSpace 𝕜 n :=
  ⟨mkAtom (vectorMass v.1)⁻¹ v.1, by
    rw [line_trace_mkAtom, inv_mul_cancel₀ (vectorMass_pos v.2).ne']⟩

lemma continuous_lineOf : Continuous (lineOf (𝕜 := 𝕜) (n := n)) := by
  exact (continuous_mkAtom.comp (((continuous_vectorMass.comp continuous_subtypeVal).inv₀
    (fun v => (vectorMass_pos v.2).ne')).prodMk continuous_subtypeVal)).subtype_mk _

lemma lineOf_fixes (v : StoredVector 𝕜 n) :
    (lineOf v).1.1.1 *ᵥ v.1 = v.1 := by
  have h : (vectorMass v.1 : 𝕜) ≠ 0 := by exact_mod_cast (vectorMass_pos v.2).ne'
  change (mkAtom _ v.1).1.1 *ᵥ v.1 = _
  rw [mkAtom_coe, coe_smul, smul_mulVec, rankOne_mulVec, ← vectorMass_coe,
    smul_smul, RCLike.ofReal_inv, inv_mul_cancel₀ h, one_smul]

theorem lineOf_range (v : StoredVector 𝕜 n) :
    LinearMap.range (lineOf v).1.1.1.mulVecLin = Submodule.span 𝕜 {v.1} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (mkAtom _ v.1).1.1 *ᵥ x ∈ _
    rw [mkAtom_coe, coe_smul, smul_mulVec, rankOne_mulVec, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨v.1, lineOf_fixes v⟩

theorem line_unit_representative (L : LineSpace 𝕜 n) :
    ∃ v : StoredVector 𝕜 n, vectorMass v.1 = 1 ∧ mkAtom 1 v.1 = L.1 := by
  have hp : 0 < atomTrace L.1 := by rw [L.2]; exact one_pos
  obtain ⟨v,hv,he⟩ := exists_atomDir (atom_ne_zero_of_trace_pos hp)
  have hm : mkAtom 1 v = L.1 := Subtype.ext (by rw [mkAtom_coe, he]; simp [atomSignReal,hp])
  refine ⟨⟨v,hv⟩, ?_, hm⟩
  simpa [line_trace_mkAtom] using (congrArg atomTrace hm).trans L.2

theorem lineOf_surjective : Function.Surjective (lineOf (𝕜 := 𝕜) (n := n)) := by
  intro L
  obtain ⟨v,hv,he⟩ := line_unit_representative L
  refine ⟨v, Subtype.ext ?_⟩
  change mkAtom (vectorMass v.1)⁻¹ v.1 = L.1
  rwa [hv,inv_one]

lemma lineOf_recover {L : LineSpace 𝕜 n} {v : Fin n → 𝕜}
    (h : L.1.1.1 *ᵥ v ≠ 0) :
    lineOf ⟨L.1.1.1 *ᵥ v,h⟩ = L := by
  obtain ⟨-,he⟩ := pivot_recovers_atom L.1 v h
  unfold pivot at he
  have hm := (congrArg atomTrace he).trans L.2
  rw [line_trace_mkAtom] at hm
  exact Subtype.ext (by
    change mkAtom (vectorMass (L.1.1.1 *ᵥ v))⁻¹ _ = _
    rw [← eq_inv_of_mul_eq_one_left hm, he])


theorem lineOf_eq_iff (v w : StoredVector 𝕜 n) :
    lineOf v = lineOf w ↔ ∃ c : 𝕜, c ≠ 0 ∧ w.1 = c • v.1 := by
  constructor
  · intro he
    have hw : w.1 ∈ LinearMap.range (lineOf v).1.1.1.mulVecLin :=
      he.symm ▸ (show w.1 ∈ LinearMap.range (lineOf w).1.1.1.mulVecLin from
        ⟨w.1, lineOf_fixes w⟩)
    rw [lineOf_range, Submodule.mem_span_singleton] at hw
    obtain ⟨c,hc⟩ := hw
    exact ⟨c, by rintro rfl; exact w.2 (by rw [← hc,zero_smul]), hc.symm⟩
  · rintro ⟨c,-,he⟩
    have hf : (lineOf v).1.1.1 *ᵥ w.1 = w.1 := by
      rw [he, Matrix.mulVec_smul, lineOf_fixes]
    have hn : (lineOf v).1.1.1 *ᵥ w.1 ≠ 0 := by rw [hf]; exact w.2
    exact (lineOf_recover hn).symm.trans (congrArg lineOf (Subtype.ext hf))

theorem line_idempotent (L : LineSpace 𝕜 n) : L.1.1.1 * L.1.1.1 = L.1.1.1 := by
  obtain ⟨v,rfl⟩ := lineOf_surjective L
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  have hj : (lineOf v).1.1.1 *ᵥ Pi.single j (1 : 𝕜) ∈ Submodule.span 𝕜 {v.1} := by
    rw [← lineOf_range]
    exact ⟨_,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hj
  rw [← hc,Matrix.mulVec_smul,lineOf_fixes]

/-- Projection space is compact as the continuous image of the Euclidean unit sphere. -/
theorem line_compact : CompactSpace (LineSpace 𝕜 n) := by
  let f := fun x : EuclideanSpace 𝕜 (Fin n) => mkAtom 1 x.ofLp
  have hc : Continuous f :=
    continuous_mkAtom.comp (continuous_const.prodMk (PiLp.continuous_ofLp 2 _))
  have he : { A : RankOneAtom 𝕜 n | atomTrace A = 1 } = f '' Metric.sphere 0 1 := by
    ext A
    constructor
    · intro h
      obtain ⟨v,hv,ha⟩ := line_unit_representative (⟨A,h⟩ : LineSpace 𝕜 n)
      refine ⟨WithLp.toLp 2 v.1, ?_, ha⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 v.1 : EuclideanSpace 𝕜 (Fin n))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; exact hv
      nlinarith [norm_nonneg (WithLp.toLp 2 v.1 : EuclideanSpace 𝕜 (Fin n))]
    · rintro ⟨x,hx,rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hx
      change atomTrace (mkAtom 1 x.ofLp) = 1
      rw [line_trace_mkAtom, one_mul, vectorMass, ← EuclideanSpace.norm_sq_eq, hx, one_pow]
  exact isCompact_iff_compactSpace.mp (he.symm ▸ ((isCompact_sphere _ _).image hc))

lemma line_nonempty (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) :
    Nonempty (LineSpace 𝕜 n) := by
  let i : Fin n := ⟨0,hn⟩
  have h : (Pi.single i 1 : Fin n → 𝕜) ≠ 0 := by
    intro he; simpa using congrFun he i
  exact ⟨lineOf ⟨_,h⟩⟩

/-- The sign of a representative may be changed at the destination of a segment.
This argument also covers one-dimensional ambient spaces. -/
theorem line_pathConnected (hn : 0 < n) :
    IsPathConnected (Set.univ : Set (LineSpace 𝕜 n)) := by
  obtain ⟨L⟩ := line_nonempty 𝕜 hn
  refine ⟨L, trivial, fun M _ => ?_⟩
  obtain ⟨v,rfl⟩ := lineOf_surjective L
  obtain ⟨w,rfl⟩ := lineOf_surjective M
  obtain ⟨z,hz,h⟩ := choose_segment (S := ⊥) (v := v.1) (w := w.1) v.2 w.2
  let u : unitInterval → StoredVector 𝕜 n :=
    fun t => ⟨(1 - (t : ℝ)) • v.1 + (t : ℝ) • z, h t⟩
  have hu : Continuous u := (((continuous_const.sub continuous_subtypeVal).smul
    continuous_const).add (continuous_subtypeVal.smul continuous_const)).subtype_mk _
  refine ⟨⟨⟨lineOf ∘ u, continuous_lineOf.comp hu⟩, ?_, ?_⟩,fun _ => trivial⟩
  · exact congrArg lineOf (Subtype.ext (by simp [u]))
  · symm
    apply (lineOf_eq_iff w (u 1)).mpr
    rcases hz with rfl|rfl
    · exact ⟨1,one_ne_zero,by simp [u]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simp [u]⟩

end StructureCompetition.RankOneAtom
