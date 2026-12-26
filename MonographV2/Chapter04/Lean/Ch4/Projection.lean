import Ch4.TrueCharts
import Prop47ActualWireOutput

/-! Chapter 4, Proposition 4.6. Euclidean projection on the actual limiting
families. The readouts include all eight free output weights. -/
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
open JointDensity
noncomputable section

def actualUnionSpaces : Set Mat33 := ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC

theorem gr8_projector_fixes_image {P:Mat33} (hP:P∈Gr8) (x:E32) :
    matVec33 P (matVec33 P x)=matVec33 P x := by
  rw [←matVec33_matMul33,(mem_Gr8_symm_idem hP).2]

theorem normSq33_pythagorean {a b:E32} (h:dot33 a b=0) :
    normSq33 (a+b)=normSq33 a+normSq33 b := by
  have h' : dot33 b a=0 := by rw [dot33_comm];exact h
  unfold normSq33
  rw [dot33_add_left,dot33_add_right,dot33_add_right,h,h']
  ring

theorem gr8_perp_orthogonal_fixed {P:Mat33} (hP:P∈Gr8) (x:E32) {y:E32}
    (hy:matVec33 P y=y) : dot33 (x-matVec33 P x) y=0 := by
  calc _ = dot33 (x-matVec33 P x) (matVec33 P y) := by rw [hy]
       _ = dot33 (matVec33 P (x-matVec33 P x)) y :=
         (dot33_matVec33_symm (mem_Gr8_symm_idem hP).1 _ _).symm
       _ = 0 := by rw [matVec33_sub_self_perp hP];simp [dot33]

theorem gr8_projection_energy {P:Mat33} (hP:P∈Gr8) (x:E32) :
    normSq33 x=normSq33 (x-matVec33 P x)+normSq33 (matVec33 P x) := by
  have hh := normSq33_pythagorean
    (gr8_perp_orthogonal_fixed hP x (gr8_projector_fixes_image hP x))
  rw [sub_add_cancel] at hh
  exact hh

theorem gr8_projection_nearest_sq {P:Mat33} (hP:P∈Gr8) (x:E32) {y:E32}
    (hy:matVec33 P y=y) :
    normSq33 (x-y)=normSq33 (x-matVec33 P x)+normSq33 (matVec33 P x-y) := by
  have hp:=gr8_perp_orthogonal_fixed hP x (gr8_projector_fixes_image hP x)
  have hq:=gr8_perp_orthogonal_fixed hP x hy
  have ho:dot33 (x-matVec33 P x) (matVec33 P x-y)=0:=by
    rw [dot33_sub_right,hp,hq,sub_self]
  have hh:=normSq33_pythagorean ho
  rw [show x-matVec33 P x+(matVec33 P x-y)=x-y by abel] at hh
  exact hh

theorem encode_normSq33 (x:E32) : ‖BCScalar.encode x‖^2=normSq33 x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold normSq33 dot33
  refine Finset.sum_congr rfl fun i _=>?_
  change (x i)^2=x i*x i
  ring

theorem encode_dist_sq (x y:E32) : dist (BCScalar.encode x) (BCScalar.encode y)^2=normSq33 (x-y):=by
  rw [dist_eq_norm,←map_sub,encode_normSq33]

theorem OmegaUnion_nonempty : OmegaUnion.Nonempty := by
  let P:=projOfPolySpace (AScalar.parse (0:Fin 35→ℝ)).head.rows
  have hP:P∈ActualSpacesA:=projOfPolySpace_wiring_mem_ActualSpacesA _
  exact ⟨P,Or.inl (Or.inl (subset_closure hP))⟩

/-- This is the actual Euclidean norm, not the product sup norm on coefficients.
A maximizing actual limiting projector is attained, and the corresponding
vector is a nearest point of the closed output cone. -/
theorem actual_projection_formula (x:E32) :
    ∃ P∈OmegaUnion,
      (∀ Q∈OmegaUnion,normSq33 (matVec33 Q x)≤normSq33 (matVec33 P x)) ∧
      Metric.infDist (BCScalar.encode x) (BCScalar.encode '' prop47Output OmegaUnion)^2=
        normSq33 x-normSq33 (matVec33 P x) := by
  have hf : Continuous (fun Q : Mat33 => matVec33 Q x) := by
    refine continuous_pi fun i => ?_
    unfold matVec33
    apply continuous_finsetSum
    intro j _
    have hrow : Continuous (fun Q : Mat33 => Q i) := continuous_apply i
    exact ((continuous_apply j).comp hrow).mul continuous_const
  have hn:Continuous (fun Q:Mat33=>normSq33 (matVec33 Q x)):=cont_dot33 hf hf
  obtain ⟨P,hP,hmax⟩:=isCompact_OmegaUnion.exists_isMaxOn OmegaUnion_nonempty hn.continuousOn
  have hp: P∈Gr8 := OmegaUnion_subset_Gr8 hP
  let y:=matVec33 P x
  let S:=BCScalar.encode '' prop47Output OmegaUnion
  have hy:BCScalar.encode y∈S:=⟨y,⟨P,hP,gr8_projector_fixes_image hp x⟩,rfl⟩
  have hnear:∀ z∈S,dist (BCScalar.encode x) (BCScalar.encode y)≤dist (BCScalar.encode x) z:=by
    intro z hz
    obtain ⟨w,⟨Q,hQ,hw⟩,rfl⟩:=hz
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [encode_dist_sq,encode_dist_sq]
    have hQgr:=OmegaUnion_subset_Gr8 hQ
    have hE:=gr8_projection_energy hp x
    have hE' := gr8_projection_energy hQgr x
    have hN:=gr8_projection_nearest_sq hQgr x hw
    have hnon:=normSq33_nonneg (matVec33 Q x-w)
    have hmax' : normSq33 (matVec33 Q x) ≤ normSq33 (matVec33 P x) := hmax hQ
    change normSq33 (x-matVec33 P x)≤normSq33 (x-w)
    linarith only [hE,hE',hN,hnon,hmax']
  have heq:Metric.infDist (BCScalar.encode x) S=dist (BCScalar.encode x) (BCScalar.encode y):=
    le_antisymm (Metric.infDist_le_dist_of_mem hy) ((Metric.le_infDist ⟨_,hy⟩).mpr hnear)
  refine ⟨P,hP,fun _ hQ => hmax hQ,?_⟩
  change Metric.infDist (BCScalar.encode x) S ^ 2=_
  rw [heq,encode_dist_sq]
  have hh:=gr8_projection_energy hp x
  change normSq33 (x-matVec33 P x)=_
  linarith only [hh]
theorem proj46_wire_eq_sum (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    Rank32.wire s (fun j => C (p j)) X =
      C (p 27) * wirePolyBasis35 s p 0 + C (p 28) * wirePolyBasis35 s p 1 +
      C (p 29) * wirePolyBasis35 s p 2 + C (p 30) * wirePolyBasis35 s p 3 +
      C (p 31) * wirePolyBasis35 s p 4 + C (p 32) * wirePolyBasis35 s p 5 +
      C (p 33) * wirePolyBasis35 s p 6 + C (p 34) * wirePolyBasis35 s p 7 := by
  have h0 : wirePolyBasis35 s p 0 = 1 := by cases s <;> rfl
  rw [h0, mul_one]
  cases s <;> rfl
theorem proj46_wire_mem_span (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    Rank32.wire s (fun j => C (p j)) X ∈ Submodule.span ℝ (Set.range (wirePolyBasis35 s p)) := by
  rw [proj46_wire_eq_sum]
  have hb : ∀ idx : Fin 8, C (p ⟨27 + idx.val, by omega⟩) * wirePolyBasis35 s p idx ∈
      Submodule.span ℝ (Set.range (wirePolyBasis35 s p)) := by
    intro idx
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (hb 0) (hb 1)) (hb 2)) (hb 3)) (hb 4)) (hb 5)) (hb 6)) (hb 7)


def fillReadout35 (v:Fin 27→ℝ) (c:Fin 8→ℝ) (i:Fin 35):ℝ :=
  if h:i.val<27 then padGate27 v i else c ⟨i.val-27,by have hi:=i.isLt;omega⟩

theorem fillReadout35_tail (v:Fin 27→ℝ) (c:Fin 8→ℝ) (i:Fin 8) :
    fillReadout35 v c ⟨27+i.val,by omega⟩=c i := by
  unfold fillReadout35
  rw [dite_eq_right (by change ¬ (27+i.val < 27); omega)]
  congr 1
  apply Fin.ext
  change 27+i.val-27=i.val
  omega

theorem fillReadout35_basis (s:Rank32.Shape) (v:Fin 27→ℝ) (c:Fin 8→ℝ) (i:Fin 8) :
    wirePolyBasis35 s (fillReadout35 v c) i=wirePolyBasis35 s (padGate27 v) i := by
  have h27 (m:Fin 35) (hm:m.val<27):fillReadout35 v c m=padGate27 v m:=dite_eq_left hm
  unfold wirePolyBasis35
  simp only [h27 0 (by decide), h27 1 (by decide), h27 2 (by decide),
    h27 3 (by decide), h27 4 (by decide), h27 5 (by decide), h27 6 (by decide),
    h27 7 (by decide), h27 8 (by decide), h27 9 (by decide), h27 10 (by decide),
    h27 11 (by decide), h27 12 (by decide), h27 13 (by decide), h27 14 (by decide),
    h27 15 (by decide), h27 16 (by decide), h27 17 (by decide), h27 18 (by decide),
    h27 19 (by decide), h27 20 (by decide), h27 21 (by decide), h27 22 (by decide),
    h27 23 (by decide), h27 24 (by decide), h27 25 (by decide), h27 26 (by decide)]

theorem sum_eight {M : Type*} [AddCommMonoid M] (p : Fin 8 → M) :
    ∑ i, p i = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc,Fin.sum_univ_one]
  rfl

theorem fillReadout35_output (s:Rank32.Shape) (v:Fin 27→ℝ) (c:Fin 8→ℝ) :
    polyToE32 (Rank32.wire s (fun j=>C (fillReadout35 v c j)) X)=
      ∑ i:Fin 8,c i • wireBasis8 s v i := by
  have h0:fillReadout35 v c 27=c 0:=fillReadout35_tail v c 0
  have h1:fillReadout35 v c 28=c 1:=fillReadout35_tail v c 1
  have h2:fillReadout35 v c 29=c 2:=fillReadout35_tail v c 2
  have h3:fillReadout35 v c 30=c 3:=fillReadout35_tail v c 3
  have h4:fillReadout35 v c 31=c 4:=fillReadout35_tail v c 4
  have h5:fillReadout35 v c 32=c 5:=fillReadout35_tail v c 5
  have h6:fillReadout35 v c 33=c 6:=fillReadout35_tail v c 6
  have h7:fillReadout35 v c 34=c 7:=fillReadout35_tail v c 7
  have hpoly : Rank32.wire s (fun j=>C (fillReadout35 v c j)) X =
      ∑ i:Fin 8,c i • wirePolyBasis35 s (padGate27 v) i := by
    rw [proj46_wire_eq_sum,sum_eight]
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,fillReadout35_basis,Polynomial.smul_eq_C_mul]
  rw [hpoly,map_sum]
  simp only [map_smul,wireBasis8,wireBasis35]

theorem actualWire_projector (s:Rank32.Shape) (p:Fin 35→ℝ) :
    polyToE32 (Rank32.wire s (fun j=>C (p j)) X)∈prop47Output actualUnionSpaces := by
  let F:=gramSchmidt8 (wireBasis35 s p)
  let P:=projOfFrame F
  obtain ⟨hF,hspan⟩:=span_gramSchmidt8 (linearIndependent_wireBasis35 s p)
  have hp : P∈actualUnionSpaces:=by
    cases s
    · exact Or.inl (Or.inl (by
        change projOfFrame (gramSchmidt8 (wireBasis35 .square16 p))∈ActualSpacesA
        rw [←projOfPolySpace_wire35_A]
        exact projOfPolySpace_wiring_mem_ActualSpacesA _))
    · exact Or.inl (Or.inr (by
        change projOfFrame (gramSchmidt8 (wireBasis35 .product20 p))∈ActualSpacesB
        rw [←projOfPolySpace_wire35_B]
        exact projOfPolySpace_bwire_mem_ActualSpacesB _))
    · exact Or.inr (by
        change projOfFrame (gramSchmidt8 (wireBasis35 .product24 p))∈ActualSpacesC
        rw [←projOfPolySpace_wire35_C]
        exact projOfPolySpace_cwire_mem_ActualSpacesC _)
  have hmem:=proj46_wire_mem_span s p
  have hmap := Submodule.mem_map_of_mem (f:=polyToE32) hmem
  rw [Submodule.map_span,←Set.range_comp] at hmap
  have hm : polyToE32 (Rank32.wire s (fun j=>C (p j)) X) ∈
      Submodule.span ℝ (Set.range (wireBasis35 s p)) := hmap
  refine ⟨P,hp,?_⟩
  rw [←mem_subspaceOfProj_iff,subspaceOfProj_projOfFrame hF,hspan]
  exact hm

theorem actualProjector_wire {x:E32} (hx:x∈prop47Output actualUnionSpaces) :
    ∃ s:Rank32.Shape,∃ p:Fin 35→ℝ,
      polyToE32 (Rank32.wire s (fun j=>C (p j)) X)=x := by
  obtain ⟨P,hP,hfix⟩:=hx
  have hh : ∃ s:Rank32.Shape, P∈Gr8 ∧ ∃ v:Fin 27→ℝ,
      ∀ i:Fin 8,matVec33 P (wireBasis8 s v i)=wireBasis8 s v i := by
    rcases hP with (h|h)|h
    · exact ⟨.square16,(mem_ActualSpaces_iff_wireBasis8 .square16 P).mp h⟩
    · exact ⟨.product20,(mem_ActualSpaces_iff_wireBasis8 .product20 P).mp h⟩
    · exact ⟨.product24,(mem_ActualSpaces_iff_wireBasis8 .product24 P).mp h⟩
  obtain ⟨s,hgr,v,hv⟩:=hh
  have he:= (eq_projOfFrame_gramSchmidt8_of_fixes hgr (linearIndependent_wireBasis8 s v) hv).1
  have hmem : x∈subspaceOfProj P:=(mem_subspaceOfProj_iff P x).mpr hfix
  rw [he] at hmem
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  exact ⟨s,fillReadout35 v c,(fillReadout35_output s v c).trans hc⟩


theorem weights_as_wire (y : BCScalar.Coefficients) :
    y ∈ allWeights ↔ ∃ s : Rank32.Shape, ∃ t : Fin 35 → ℝ,
      BCScalar.coeffs (Rank32.wire s (fun j => C (t j)) X) = y := by
  constructor
  · rintro ((⟨v,rfl⟩ | ⟨v,rfl⟩) | ⟨v,rfl⟩)
    · exact ⟨.square16,v,rfl⟩
    · exact ⟨.product20,v,rfl⟩
    · exact ⟨.product24,v,rfl⟩
  rintro ⟨s,t,rfl⟩
  cases s with
  | square16 => exact Or.inl (Or.inl ⟨t,rfl⟩)
  | product20 => exact Or.inl (Or.inr ⟨t,rfl⟩)
  | product24 => exact Or.inr ⟨t,rfl⟩

theorem actual_wireUnion_eq : allWeights = BCScalar.encode '' prop47Output actualUnionSpaces := by
  ext y
  rw [weights_as_wire]
  constructor
  · rintro ⟨s,p,rfl⟩
    exact ⟨_,actualWire_projector s p,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,p,h⟩:=actualProjector_wire hx
    exact ⟨s,p,congrArg BCScalar.encode h⟩

theorem actual_wireUnion_closed_eq :
    closure exactOutputs = BCScalar.encode '' prop47Output OmegaUnion := by
  have he : BCScalar.encode '' closure (prop47Output actualUnionSpaces) =
      closure (BCScalar.encode '' prop47Output actualUnionSpaces) :=
    BCScalar.encode.toHomeomorph.image_closure _
  rw [exact_closure, ← weights_closure,actual_wireUnion_eq,← he]
  rw [actualUnionSpaces,prop47_actual_closed_dominant_output]

theorem published_prop46 (x:E32) :
    ∃ P∈OmegaUnion,
      (∀ Q∈OmegaUnion,normSq33 (matVec33 Q x)≤normSq33 (matVec33 P x)) ∧
      Metric.infDist (BCScalar.encode x) (closure exactOutputs)^2=
        normSq33 x-normSq33 (matVec33 P x) := by
  rw [actual_wireUnion_closed_eq]
  exact actual_projection_formula x

end
end MultiplicationBudget.DropUnion

#print axioms MultiplicationBudget.DropUnion.actualUnionSpaces
#print axioms MultiplicationBudget.DropUnion.gr8_projector_fixes_image
#print axioms MultiplicationBudget.DropUnion.normSq33_pythagorean
#print axioms MultiplicationBudget.DropUnion.gr8_perp_orthogonal_fixed
#print axioms MultiplicationBudget.DropUnion.gr8_projection_energy
#print axioms MultiplicationBudget.DropUnion.gr8_projection_nearest_sq
#print axioms MultiplicationBudget.DropUnion.encode_normSq33
#print axioms MultiplicationBudget.DropUnion.encode_dist_sq
#print axioms MultiplicationBudget.DropUnion.OmegaUnion_nonempty
#print axioms MultiplicationBudget.DropUnion.actual_projection_formula
#print axioms MultiplicationBudget.DropUnion.proj46_wire_eq_sum
#print axioms MultiplicationBudget.DropUnion.proj46_wire_mem_span
#print axioms MultiplicationBudget.DropUnion.fillReadout35
#print axioms MultiplicationBudget.DropUnion.fillReadout35_tail
#print axioms MultiplicationBudget.DropUnion.fillReadout35_basis
#print axioms MultiplicationBudget.DropUnion.fillReadout35_output
#print axioms MultiplicationBudget.DropUnion.actualWire_projector
#print axioms MultiplicationBudget.DropUnion.actualProjector_wire
#print axioms MultiplicationBudget.DropUnion.weights_as_wire
#print axioms MultiplicationBudget.DropUnion.actual_wireUnion_eq
#print axioms MultiplicationBudget.DropUnion.actual_wireUnion_closed_eq
#print axioms MultiplicationBudget.DropUnion.published_prop46

#print axioms MultiplicationBudget.DropUnion.sum_eight
