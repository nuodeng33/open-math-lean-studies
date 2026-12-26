import Ch4.DropSphere
import Mathlib.Topology.Covering.Basic

/-! The actual degree-drop projectors form real projective 24-space.
The unit representatives give a two-sheeted covering by S²⁴. -/
namespace MultiplicationBudget.DropUnion.DegreeDrop
open Set Topology
noncomputable section

def opposite (P : DropSphere24) : DropSphere24 :=
  ⟨-P.val,by
    refine ⟨fun i hi => by simp [P.property.1 i hi],?_,?_⟩
    · change -P.val (Fin.last 32) = 0
      rw [show P.val (Fin.last 32) = 0 from P.property.2.1,neg_zero]
    simpa only [normSq33,dot33,Pi.neg_apply,neg_mul_neg] using P.property.2.2⟩

theorem opposite_continuous : Continuous opposite :=
  (continuous_subtypeVal.neg).subtype_mk _

theorem opposite_twice (P : DropSphere24) : opposite (opposite P) = P :=
  Subtype.ext (neg_neg P.val)

theorem opposite_ne (P : DropSphere24) : P ≠ opposite P := by
  intro h
  have he : P.val = -P.val := congrArg Subtype.val h
  have hz : P.val = 0 := by
    funext i
    have hi : P.val i = -P.val i := congrFun he i
    change P.val i = 0
    linarith only [hi]
  have hv := (normSq33_eq_zero_iff _).mpr hz
  exact one_ne_zero (P.property.2.2.symm.trans hv)

theorem line_iff (P Q : DropSphere24) :
    line P = line Q ↔ P = Q ∨ P = opposite Q := by
  rw [line,line,Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨t,ht⟩
    have hn := congrArg norm ht
    rw [norm_smul,trim_unit,trim_unit,mul_one,Real.norm_eq_abs] at hn
    have he : t • Q.val = P.val := by
      have h := congrArg pad ht
      rwa [pad_scale,pad_trim Q.property,pad_trim P.property] at h
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with h|h
    · left
      apply Subtype.ext
      rw [h,one_smul] at he
      exact he.symm
    right
    apply Subtype.ext
    rw [h,neg_one_smul] at he
    exact he.symm
  rintro (rfl|rfl)
  · exact ⟨1,one_smul _ _⟩
  refine ⟨-1,?_⟩
  rw [←trim_scale,neg_one_smul]
  rfl

def lowEntry (i j : Fin 33) :=
  ∑ k : Fin 7, ebasis ⟨k.val,by omega⟩ i * ebasis ⟨k.val,by omega⟩ j

theorem sphere_entry (P : E32) (i j : Fin 33) :
    sphereProj P i j = lowEntry i j + P i*P j := by
  unfold sphereProj projOfFrame
  rw [Fin.sum_univ_castSucc]
  simp [sphereFrame, lowEntry]

theorem projector_iff (P Q : DropSphere24) :
    sphereProj P.val = sphereProj Q.val ↔ P = Q ∨ P = opposite Q := by
  constructor
  · intro h
    have h₁ (i j : Fin 33) : P.val i*P.val j = Q.val i*Q.val j := by
      have he := congrFun (congrFun h i) j
      rw [sphere_entry,sphere_entry] at he
      exact add_left_cancel he
    have hn : Q.val ≠ 0 := fun h =>
      one_ne_zero (Q.property.2.2.symm.trans ((normSq33_eq_zero_iff _).mpr h))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hs : P.val i ^ 2 = Q.val i ^ 2 := by rw [sq,sq,h₁]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
    · left
      apply Subtype.ext
      funext j
      apply mul_left_cancel₀ hi
      rw [← he,h₁,he]
    right
    apply Subtype.ext
    funext j
    change P.val j = -Q.val j
    have ht := h₁ i j
    rw [he,neg_mul] at ht
    apply mul_left_cancel₀ hi
    rw [mul_neg]
    exact neg_eq_iff_eq_neg.mp ht
  rintro (rfl|rfl)
  · rfl
  funext i j
  rw [sphere_entry,sphere_entry]
  change lowEntry i j + (-Q.val i)*(-Q.val j) = _
  rw [neg_mul_neg]

def family := sphereProj '' DropSphere24

def doubleCover (P : DropSphere24) : family := ⟨sphereProj P.val,P.val,P.property,rfl⟩

theorem doubleCover_continuous : Continuous doubleCover :=
  (continuous_sphereProj.comp continuous_subtypeVal).subtype_mk _

theorem doubleCover_surjective : Function.Surjective doubleCover := by
  rintro ⟨_,p,hp,rfl⟩
  exact ⟨⟨p,hp⟩,rfl⟩

theorem doubleCover_iff (P Q : DropSphere24) :
    doubleCover P = doubleCover Q ↔ P = Q ∨ P = opposite Q :=
  Subtype.ext_iff.trans (projector_iff P Q)

theorem exactly_two (T : family) :
    ∃ P Q : DropSphere24, P ≠ Q ∧ ∀ R, doubleCover R = T ↔ R = P ∨ R = Q := by
  obtain ⟨P,rfl⟩ := doubleCover_surjective T
  exact ⟨P,opposite P,opposite_ne P,fun R => doubleCover_iff R P⟩

theorem doubleCover_open : IsOpenMap doubleCover := by
  let := sphere_compact
  have hq := doubleCover_continuous.isClosedMap.isQuotientMap
    doubleCover_continuous doubleCover_surjective
  intro U hU
  have he : doubleCover ⁻¹' (doubleCover '' U) = U ∪ opposite ⁻¹' U := by
    ext P
    constructor
    · rintro ⟨Q,hQ,h⟩
      rcases (doubleCover_iff Q P).mp h with rfl|rfl
      · exact Or.inl hQ
      exact Or.inr hQ
    rintro (h|h)
    · exact ⟨P,h,rfl⟩
    exact ⟨opposite P,h,(doubleCover_iff _ _).mpr (Or.inr rfl)⟩
  rw [← hq.isOpen_preimage, he]
  exact hU.union (hU.preimage opposite_continuous)

theorem doubleCover_isCoveringMap : IsCoveringMap doubleCover := by
  let := sphere_compact
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro P
  obtain ⟨U,V,hU,hV,hP,hN,hdis⟩ := t2_separation (opposite_ne P)
  let W := U ∩ opposite ⁻¹' V
  have ho : IsOpen W := hU.inter (hV.preimage opposite_continuous)
  have hi : W.InjOn doubleCover := by
    intro x hx y hy he
    rcases (doubleCover_iff x y).mp he with h|h
    · exact h
    exact False.elim (Set.disjoint_left.mp hdis hx.1 (h.symm ▸ hy.2))
  refine ⟨W,ho.mem_nhds ⟨hP,hN⟩,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ?_⟩
  exact ⟨doubleCover_continuous.comp continuous_subtypeVal,
    Set.injOn_iff_injective.mp hi,doubleCover_open.comp ho.isOpenMap_subtypeVal⟩

def parameterize : Projective24 → family :=
  Projectivization.lift (doubleCover ∘ normalize) (by
    intro a b t h
    apply (doubleCover_iff _ _).mpr
    apply (line_iff _ _).mp
    rw [line_normalize,line_normalize]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨t,h.symm⟩)

theorem parameterize_continuous : Continuous parameterize :=
  Projectivization.continuous_iff.mpr (doubleCover_continuous.comp normalize_continuous)

theorem parameterize_line (P : DropSphere24) : parameterize (line P) = doubleCover P := by
  let v : Punctured := ⟨trim P.val,trim_ne P⟩
  change doubleCover (normalize v) = doubleCover P
  exact (doubleCover_iff _ _).mpr ((line_iff _ _).mp (line_normalize v))

theorem parameterize_bijective : Function.Bijective parameterize := by
  constructor
  · intro x y h
    obtain ⟨P,rfl⟩ := line_surjective x
    obtain ⟨Q,rfl⟩ := line_surjective y
    rw [parameterize_line,parameterize_line] at h
    exact (line_iff P Q).mpr ((doubleCover_iff P Q).mp h)
  intro W
  obtain ⟨P,rfl⟩ := doubleCover_surjective W
  exact ⟨line P,parameterize_line P⟩

def projectiveHomeo : Projective24 ≃ₜ family := by
  let := projective_compact
  exact Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective parameterize parameterize_bijective) parameterize_continuous

theorem family_in_all_three : family ⊆ DropLocusA ∩ DropLocusB ∩ DropLocusC := by
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨⟨sphereProj_mem_DropLocusA hP,sphereProj_mem_DropLocusB hP⟩,
    sphereProj_mem_DropLocusC hP⟩

#print axioms opposite
#print axioms opposite_continuous
#print axioms opposite_twice
#print axioms opposite_ne
#print axioms line_iff
#print axioms lowEntry
#print axioms sphere_entry
#print axioms projector_iff
#print axioms family
#print axioms doubleCover
#print axioms doubleCover_continuous
#print axioms doubleCover_surjective
#print axioms doubleCover_iff
#print axioms exactly_two
#print axioms doubleCover_open
#print axioms doubleCover_isCoveringMap
#print axioms parameterize
#print axioms parameterize_continuous
#print axioms parameterize_line
#print axioms parameterize_bijective
#print axioms projectiveHomeo
#print axioms family_in_all_three
end
end MultiplicationBudget.DropUnion.DegreeDrop
