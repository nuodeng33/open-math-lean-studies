import SignBudget.Model
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
open Set Filter Topology
namespace MF01.General
noncomputable section
set_option linter.unusedSectionVars false
variable {P Y : Type*} [TopologicalSpace P] [MetricSpace Y]

def outputClosure (f : P → Y) : Set Y := closure (range f)

/-- The local relative openness locus in GENERAL §1. -/
def openLocus (f : P → Y) : Set P :=
  {x | ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (f x), V ∩ outputClosure f ⊆ f '' U}

def robustLocus (f : P → Y) := interior (openLocus f)

/-- An open restriction into the closed output, using ambient open sets. -/
def openRestriction (f : P → Y) (S : Set P) : Prop :=
  ∀ U : Set P, IsOpen U → ∃ V : Set Y, IsOpen V ∧ f '' (U ∩ S) = V ∩ outputClosure f

def maximalLocus (f : P → Y) : Set P := ⋃ S : Set P, ⋃ (_ : openRestriction f S), S

theorem robust_subset_open (f : P → Y) : robustLocus f ⊆ openLocus f := interior_subset

theorem maximal_subset_open (f : P → Y) : maximalLocus f ⊆ openLocus f := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨S,hS⟩
  rcases mem_iUnion.mp hS with ⟨ho,hx⟩
  intro U hU
  obtain ⟨W,hWU,hW,hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V,hV,he⟩ := ho W hW
  have hxV : f x ∈ V := (show f x ∈ V ∩ outputClosure f by rw [← he]; exact mem_image_of_mem _ ⟨hxW,hx⟩).1
  exact ⟨V,hV.mem_nhds hxV,by rw [← he]; exact image_mono (fun _ hz => hWU hz.1)⟩

theorem robust_openRestriction (f : P → Y) : openRestriction f (robustLocus f) := by
  intro U hU
  let W := U ∩ robustLocus f
  have hW : IsOpen W := hU.inter isOpen_interior
  let V := ⋃ x : W, ⋃ T : {T : Set Y // IsOpen T ∧ f x.val ∈ T ∧ T ∩ outputClosure f ⊆ f '' W}, T.val
  have hV : IsOpen V := isOpen_iUnion fun x => isOpen_iUnion fun T => T.property.1
  refine ⟨V,hV,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hxO : x ∈ openLocus f := robust_subset_open f hx.2
    obtain ⟨T,hT,hsub⟩ := hxO W (hW.mem_nhds hx)
    obtain ⟨Q,hQT,hQ,hxQ⟩ := mem_nhds_iff.mp hT
    refine ⟨mem_iUnion.mpr ⟨⟨x,hx⟩, mem_iUnion.mpr ⟨⟨Q,hQ,hxQ,fun _ hz => hsub ⟨hQT hz.1,hz.2⟩⟩,hxQ⟩⟩, subset_closure ⟨x,rfl⟩⟩
  · intro hy
    rcases mem_iUnion.mp hy.1 with ⟨x,hx⟩
    rcases mem_iUnion.mp hx with ⟨T,hT⟩
    exact T.property.2.2 ⟨hT,hy.2⟩

theorem robust_subset_maximal (f : P → Y) : robustLocus f ⊆ maximalLocus f := by
  intro x hx
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨robust_openRestriction f,hx⟩⟩

/-- Any component meeting the finite dense family contains one entire connected cell. -/
theorem component_contains_cell {ι : Type*} [Finite ι] (G : ι → Set P)
    (hc : ∀ i, IsConnected (G i)) (hd : Dense (⋃ i, G i)) {S : Set P}
    (hS : (⋃ i, G i) ⊆ S) {x : P} (hx : x ∈ S) :
    ∃ i, G i ⊆ connectedComponentIn S x := by
  have hcl : x ∈ closure (⋃ i, G i) := hd x
  rw [closure_iUnion_of_finite] at hcl
  obtain ⟨i,hi⟩ := mem_iUnion.mp hcl
  refine ⟨i,?_⟩
  have hsub : insert x (G i) ⊆ closure (G i) := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|hz
    · exact hi
    · exact subset_closure hz
  have hconn := (hc i).isPreconnected.subset_closure (subset_insert x _) hsub
  have hsubS : insert x (G i) ⊆ S := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|hz
    · exact hx
    · exact hS (mem_iUnion.mpr ⟨i,hz⟩)
  exact (subset_insert x _).trans (hconn.subset_connectedComponentIn (mem_insert x _) hsubS)

/-- Once the cells' closures are sign images and the involution preserves
the whole profile, approximation works with one weight for all gaps. -/
theorem cell_uniform_profile {ι : Type*} {D : Type*} (G : ι → Set P)
    (f : P → Y) (B : Bool → Set Y) (sgn : ι → Bool)
    (symm : Y → Y) (err : D → Y → ℝ)
    (hL : outputClosure f = B false ∪ B true)
    (hcl : ∀ i, closure (f '' G i) = B (sgn i))
    (hsym : ∀ b p, p ∈ B b → symm p ∈ B (!b))
    (herr : ∀ d p, err d (symm p) = err d p)
    (huc : ∀ η > 0, ∃ r > 0, ∀ p q, dist p q < r → ∀ d, |err d p - err d q| < η)
    (i : ι) (p : Y) (hp : p ∈ outputClosure f) (η : ℝ) (hη : 0 < η) :
    ∃ θ ∈ G i, ∀ d, |err d (f θ) - err d p| < η := by
  have hq : ∃ q ∈ B (sgn i), ∀ d, err d q = err d p := by
    rw [hL] at hp
    cases h : sgn i
    · rcases hp with hp|hp
      · exact ⟨p,hp,fun _ => rfl⟩
      · exact ⟨symm p,hsym true p hp,fun d => herr d p⟩
    · rcases hp with hp|hp
      · exact ⟨symm p,hsym false p hp,fun d => herr d p⟩
      · exact ⟨p,hp,fun _ => rfl⟩
  obtain ⟨q,hq,he⟩ := hq
  rw [← hcl i] at hq
  obtain ⟨r,hr,hclose⟩ := huc η hη
  obtain ⟨z,⟨θ,hθ,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp hq r hr
  exact ⟨θ,hθ,fun d => by rw [← he d]; exact hclose _ _ (by simpa [dist_comm] using hz) d⟩

theorem component_infimum {D : Type*} (f : P → Y) (err : D → Y → ℝ)
    (hnonneg : ∀ d p, 0 ≤ err d p) {C : Set P} (hne : C.Nonempty)
    (happrox : ∀ p ∈ outputClosure f, ∀ η > 0, ∃ θ ∈ C, ∀ d, |err d (f θ) - err d p| < η)
    (d : D) :
    sInf ((fun θ => err d (f θ)) '' C) = sInf (range (fun θ => err d (f θ))) := by
  let A := (fun θ => err d (f θ)) '' C
  let T := range (fun θ => err d (f θ))
  have hA : A.Nonempty := hne.image _
  have hT : T.Nonempty := hA.mono (image_subset_range _ _)
  have hbA : BddBelow A := ⟨0,by rintro _ ⟨x,_,rfl⟩; exact hnonneg d (f x)⟩
  have hbT : BddBelow T := ⟨0,by rintro _ ⟨x,rfl⟩; exact hnonneg d (f x)⟩
  apply le_antisymm
  · apply le_csInf hT
    rintro _ ⟨x,rfl⟩
    by_contra! hlt
    obtain ⟨θ,hθ,hθe⟩ := happrox (f x) (subset_closure ⟨x,rfl⟩) (sInf A - err d (f x)) (sub_pos.mpr hlt)
    have hlo := csInf_le hbA (show err d (f θ) ∈ A from ⟨θ,hθ,rfl⟩)
    have hh := (abs_lt.mp (hθe d)).2
    linarith
  · exact csInf_le_csInf hbT hA (image_subset_range _ _)
end
end MF01.General
