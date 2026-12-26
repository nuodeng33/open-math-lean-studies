import TrueFlagFamily
namespace MF01.General
open Set
noncomputable section
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem hasThinCover_image {Z:Set E} {q:E→G} (hq:Differentiable ℝ q) (h:HasThinCover F Z) :
    HasThinCover F (q '' Z) := by
  obtain ⟨f,s,hs⟩ := h
  exact ⟨_,_,thin_image hq hs⟩

theorem hasThinCover_prod {Z:Set E} (h:HasThinCover F Z) :
    HasThinCover (F × G) (Z ×ˢ (univ:Set G)) := by
  obtain ⟨f,s,hs⟩ := h
  refine ⟨fun n w => (f n w.1,w.2),fun n => s n ×ˢ univ,?_,?_⟩
  · intro n
    have hm : MapsTo Prod.fst (s n ×ˢ (univ:Set G)) (s n) := fun _ hw => hw.1
    exact ((hs.1 n).comp differentiable_fst.differentiableOn hm).prodMk differentiable_snd.differentiableOn
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨n,z,hz,rfl⟩ := mem_iUnion.mp (hs.2 hx)
    exact mem_iUnion.mpr ⟨n,(z,y),⟨hz,hy⟩,rfl⟩

theorem hasThinCover_change [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {Z:Set E}
    (h:HasThinCover F Z) (hEq : Module.finrank ℝ G=Module.finrank ℝ F) :
    HasThinCover G Z := by
  obtain ⟨f,s,hs⟩ := h
  let e := (LinearEquiv.ofFinrankEq _ _ hEq).toContinuousLinearEquiv
  refine ⟨fun n => f n ∘ e,fun n => e ⁻¹' s n,?_,?_⟩
  · intro n
    exact (hs.1 n).comp e.differentiable.differentiableOn (fun _ hx => hx)
  · intro z hz
    obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp (hs.2 hz)
    exact mem_iUnion.mpr ⟨n,e.symm x,by simpa using hx,by simp⟩

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
abbrev Dom4 (P₀ : Type*) := P₀ × R2 × R2

def pairDependent (a b:R3) : Prop := ∀ i j, a i*b j=a j*b i

theorem proportional_of_dependent {a b:R3} (h:pairDependent a b) (hb:b≠0) :
    ∃ t:ℝ,a=t • b := by
  have H : ∃ j,b j≠0 := by
    by_contra! H
    exact hb (funext H)
  obtain ⟨j,hj⟩ := H
  refine ⟨a j/b j,?_⟩
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  have he := h i j
  field_simp [hj]
  linarith

theorem pairDependent_symm {a b:R3} (h:pairDependent a b) : pairDependent b a := by
  intro i j
  rw [mul_comm (b i),mul_comm (b j)]
  exact (h i j).symm

def dependenceSet (F1 F2:AffineFamily P₀) : Set (P₀ × R3 × R3) :=
  {w | pairDependent (F1.value (w.1,w.2.1)) (F2.value (w.1,w.2.2))}

def firstZero (F:AffineFamily P₀) : Set (P₀ × R3 × R3) :=
  {w | F.value (w.1,w.2.1)=0}

def swapUV (w:P₀ × R3 × R3) : P₀ × R3 × R3 := (w.1,w.2.2,w.2.1)

omit [FiniteDimensional ℝ P₀] in
theorem swapUV_diff : Differentiable ℝ (swapUV : P₀ × R3 × R3 → P₀ × R3 × R3) := by
  unfold swapUV
  fun_prop

theorem firstZero_cover {F:AffineFamily P₀} (h:F.Smooth) (hshape:F.HighShape) :
    HasThinCover (Dom4 P₀) (firstZero F) := by
  have h0 := hasThinCover_prod (G := R3) (zero_cover h hshape)
  let r : (P₀ × R3) × R3 → P₀ × R3 × R3 := fun w => (w.1.1,w.1.2,w.2)
  have hr : Differentiable ℝ r := by unfold r; fun_prop
  apply hasThinCover_mono (hasThinCover_change (hasThinCover_image hr h0) (by simp [Dom4,Module.finrank_prod,R2,R3]))
  rintro ⟨p,u,v⟩ hu
  exact ⟨((p,u),v),⟨hu,mem_univ _⟩,rfl⟩

theorem regular_cover {F1 F2:AffineFamily P₀} (h1:F1.Smooth) (h2:F2.Smooth) :
    HasThinCover (Dom4 P₀) (collinearRegular F1.value F2.value) := by
  apply hasThinCover_change (regular_collinear_cover (family_value_smooth h1) (family_value_smooth h2))
  simp [Dom4,Module.finrank_prod,R2,R3]

def dependencePieces (F1 F2:AffineFamily P₀) (i:Fin 5) : Set (P₀ × R3 × R3) :=
  ![firstZero F1,swapUV '' firstZero F2,bothSingular F1 F2,
    collinearRegular F1.value F2.value,swapUV '' collinearRegular F2.value F1.value] i

theorem dependence_cover {F1 F2:AffineFamily P₀} (h1:F1.Smooth) (h2:F2.Smooth)
    (hh1:F1.HighShape) (hh2:F2.HighShape) :
    HasThinCover (Dom4 P₀) (dependenceSet F1 F2) := by
  apply hasThinCover_mono (hasThinCover_iUnion (Z := dependencePieces F1 F2) ?_)
  · rintro ⟨p,u,v⟩ hd
    by_cases h0 : F1.value (p,u)=0
    · exact mem_iUnion.mpr ⟨0,h0⟩
    by_cases h1' : F2.value (p,v)=0
    · exact mem_iUnion.mpr ⟨1,⟨(p,v,u),h1',rfl⟩⟩
    by_cases hJ1 : MvPolynomial.eval u (F1.detPoly p)=0
    · by_cases hJ2 : MvPolynomial.eval v (F2.detPoly p)=0
      · exact mem_iUnion.mpr ⟨2,hJ1,hJ2⟩
      · obtain ⟨t,ht⟩ := proportional_of_dependent (pairDependent_symm hd) h0
        exact mem_iUnion.mpr ⟨4,⟨(p,v,u),⟨t,ht,family_regular p v hJ2⟩,rfl⟩⟩
    · obtain ⟨t,ht⟩ := proportional_of_dependent hd h1'
      exact mem_iUnion.mpr ⟨3,t,ht,family_regular p u hJ1⟩
  · intro i
    fin_cases i
    · exact firstZero_cover h1 hh1
    · exact hasThinCover_image swapUV_diff (firstZero_cover h2 hh2)
    · exact both_singular_cover h1 h2
    · exact regular_cover h1 h2
    · exact hasThinCover_image swapUV_diff (regular_cover h2 h1)

theorem dependence_dense_path {F1 F2:AffineFamily P₀} (h1:F1.Smooth) (h2:F2.Smooth)
    (hh1:F1.HighShape) (hh2:F2.HighShape) {U : Set (P₀ × R3 × R3)}
    (ho:IsOpen U) (hu:U.Nonempty) (hc:Convex ℝ U) :
    U⊆closure (U \ dependenceSet F1 F2) ∧ IsPathConnected (U \ dependenceSet F1 F2) := by
  obtain ⟨g,s,hs⟩ := dependence_cover h1 h2 hh1 hh2
  exact dense_path_complement hs scalar_pair_dimension ho hu hc

#print axioms dependence_cover
#print axioms dependence_dense_path
end
end MF01.General
