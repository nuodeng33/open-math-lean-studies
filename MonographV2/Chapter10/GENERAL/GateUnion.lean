import FourthExclusion
namespace MF01.General
open Set
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

omit [NormedSpace ℝ P₀] in
theorem fourth_bad_closed : IsClosed (fourthBad : Set (P₀ × R4)) := by
  change IsClosed ({w : P₀ × R4 | w.2 0*w.2 1=0} ∩ {w : P₀ × R4 | w.2 2*w.2 3=0})
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

theorem dependence_closed {F1 F2:AffineFamily P₀} (h1:F1.Smooth) (h2:F2.Smooth) :
    IsClosed (dependenceSet F1 F2) := by
  have H1 := (family_value_smooth h1).continuous
  have H2 := (family_value_smooth h2).continuous
  have eq : dependenceSet F1 F2 =
      ⋂ i:Fin 3, ⋂ j:Fin 3, {w : P₀ × R3 × R3 |
        F1.value (w.1,w.2.1) i*F2.value (w.1,w.2.2) j =
        F1.value (w.1,w.2.1) j*F2.value (w.1,w.2.2) i} := by
    ext w
    simp [dependenceSet,pairDependent]
  rw [eq]
  have c1 : Continuous (fun w : P₀ × R3 × R3 => F1.value (w.1,w.2.1)) := H1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have c2 : Continuous (fun w : P₀ × R3 × R3 => F2.value (w.1,w.2.2)) := H2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  refine isClosed_iInter (fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_)
  · exact ((continuous_apply i).comp c1).mul ((continuous_apply j).comp c2)
  · exact ((continuous_apply j).comp c1).mul ((continuous_apply i).comp c2)

theorem true_dependence_closed (N:P₀→ℕ→P) (Z1 Z2:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p,∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=Polynomial.X^2) (h2:∀ p,N p 2=Polynomial.X^4)
    (hsN:∀ j,CoeffSmooth (fun p=>N p j)) (hs1:CoeffSmooth Z1) (hs2:CoeffSmooth Z2) :
    IsClosed (trueDependence N Z1 Z2 k) := by
  rw [true_dependence_eq N Z1 Z2 k hk hd hm h1 h2]
  exact dependence_closed (trueFamily_smooth hsN hs1 k) (trueFamily_smooth hsN hs2 k)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev CodimTwo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E - 2) → ℝ

/-- Coordinate changes between gate-specific parameter charts preserve
the two missing dimensions; no independence between different exclusions
is assumed. -/
theorem transport_thin {Z:Set G} {W:Set E} {q:G→E} (hq:Differentiable ℝ q)
    (h:HasThinCover F Z) (hW:W⊆q '' Z) (hcodim:Module.finrank ℝ F+2=Module.finrank ℝ E) :
    HasThinCover (CodimTwo E) W := by
  apply hasThinCover_mono (hasThinCover_change (hasThinCover_image hq h) ?_) hW
  simp [CodimTwo]
  omega

theorem transported_fourth [FiniteDimensional ℝ P₀] {W:Set E}
    {q:P₀ × R4→E} (hq:Differentiable ℝ q) (hW:W⊆q '' fourthBad)
    (hd:Module.finrank ℝ E=Module.finrank ℝ (P₀ × R4)) :
    HasThinCover (CodimTwo E) W := by
  apply transport_thin hq (fourth_bad_cover (P₀:=P₀)) hW
  rw [hd]
  simp [Module.finrank_prod,R2,R4]

theorem transported_dependence [FiniteDimensional ℝ P₀]
    (N:P₀→ℕ→P) (Z1 Z2:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p,∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=Polynomial.X^2) (h2:∀ p,N p 2=Polynomial.X^4)
    (hz1:∀ p,(Z1 p).natDegree≤2^k/2) (hz2:∀ p,(Z2 p).natDegree≤2^k/2)
    (hsN:∀ j,CoeffSmooth (fun p=>N p j)) (hs1:CoeffSmooth Z1) (hs2:CoeffSmooth Z2)
    {W:Set E} {q:P₀ × R3 × R3→E} (hq:Differentiable ℝ q) (hW:W⊆q '' trueDependence N Z1 Z2 k)
    (hDim:Module.finrank ℝ E=Module.finrank ℝ (P₀ × R3 × R3)) :
    HasThinCover (CodimTwo E) W := by
  apply transport_thin hq (true_dependence_cover N Z1 Z2 k hk hd hm h1 h2 hz1 hz2 hsN hs1 hs2) hW
  rw [hDim]
  simp [Dom4,Module.finrank_prod,R2,R3]

/-- The exact finite union of excluded sets leaves an open, dense,
path-connected cell. The theorem allows an empty family (early m). -/
theorem all_exclusions_dense_path {I : Type*} [Finite I] {W:I→Set E}
    (hc:∀ i,IsClosed (W i)) (ht:∀ i,HasThinCover (CodimTwo E) (W i))
    (hDim:2≤Module.finrank ℝ E) {U:Set E}
    (ho:IsOpen U) (hu:U.Nonempty) (hconv:Convex ℝ U) :
    IsOpen (U \ ⋃ i,W i) ∧ U⊆closure (U \ ⋃ i,W i) ∧ IsPathConnected (U \ ⋃ i,W i) := by
  refine ⟨ho.sdiff (isClosed_iUnion_of_finite hc),?_⟩
  by_cases hne:Nonempty I
  · let _ := hne
    obtain ⟨g,s,hs⟩ := hasThinCover_iUnion ht
    apply dense_path_complement hs ?_ ho hu hconv
    simp [CodimTwo]
    omega
  · have he : (⋃ i,W i)=∅ := by
      ext x
      simp only [mem_iUnion,mem_empty_iff_false,iff_false]
      rintro ⟨i,_⟩
      exact hne ⟨i⟩
    rw [he,sdiff_empty]
    exact ⟨subset_closure,hconv.isPathConnected hu⟩

#print axioms transported_fourth
#print axioms transported_dependence
#print axioms all_exclusions_dense_path
end
end MF01.General
