import ErrorConsumer
import Mathlib.Topology.Connected.PathConnected
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section
set_option linter.unusedSectionVars false
variable {P : Type*} [TopologicalSpace P]

/-- The union is itself an open restriction, not merely a union of witnesses. -/
theorem maximal_openRestriction {Y : Type*} [MetricSpace Y] (f : P → Y) :
    openRestriction f (maximalLocus f) := by
  classical
  intro U hU
  let V := ⋃ S : {S : Set P // openRestriction f S},
    ⋃ T : {T : Set Y // IsOpen T ∧ f '' (U ∩ S.val) = T ∩ outputClosure f}, T.val
  refine ⟨V,isOpen_iUnion fun S => isOpen_iUnion fun T => T.property.1,?_⟩
  ext y
  constructor
  · rintro ⟨x,⟨hxU,hxM⟩,rfl⟩
    obtain ⟨S,hS⟩ := mem_iUnion.mp hxM
    obtain ⟨hopen,hxS⟩ := mem_iUnion.mp hS
    obtain ⟨T,hT,he⟩ := hopen U hU
    have hxy : f x ∈ T ∩ outputClosure f := by rw [← he]; exact ⟨x,⟨hxU,hxS⟩,rfl⟩
    exact ⟨mem_iUnion.mpr ⟨⟨S,hopen⟩,mem_iUnion.mpr ⟨⟨T,hT,he⟩,hxy.1⟩⟩,hxy.2⟩
  · rintro ⟨hy,hyL⟩
    obtain ⟨S,hS⟩ := mem_iUnion.mp hy
    obtain ⟨T,hT⟩ := mem_iUnion.mp hS
    have hxy : y ∈ T.val ∩ outputClosure f := ⟨hT,hyL⟩
    rw [← T.property.2] at hxy
    obtain ⟨x,⟨hxU,hxS⟩,rfl⟩ := hxy
    exact ⟨x,⟨hxU,mem_iUnion.mpr ⟨S.val,mem_iUnion.mpr ⟨S.property,hxS⟩⟩⟩,rfl⟩

def profileDistance {n : ℕ} (p q : Coeff n) : ℝ :=
  sSup (range fun δ : Gap => |profile δ p-profile δ q|)

theorem profileDistance_lt_of_all_lt_half {n : ℕ} {p q : Coeff n} {η : ℝ}
    (hη : η > 0) (h : ∀ δ : Gap, |profile δ p-profile δ q| < η/2) :
    profileDistance p q < η := by
  have hne : (range fun δ : Gap => |profile δ p-profile δ q|).Nonempty :=
    ⟨_,⟨⟨1/2,by norm_num,by norm_num⟩,rfl⟩⟩
  exact (csSup_le hne (by rintro _ ⟨δ,rfl⟩; exact (h δ).le)).trans_lt (by linarith)

theorem general_component_profile_sup {m : ℕ} {ι : Type*} [Finite ι]
    (f : P → Coeff (2^m)) (G : ι → Set P)
    (B : Bool → Set (Coeff (2^m))) (sgn : ι → Bool)
    (hc : ∀ i, IsPathConnected (G i)) (ho : ∀ i, IsOpen (G i))
    (hd : Dense (⋃ i, G i)) (hG : (⋃ i,G i) ⊆ robustLocus f)
    (hL : outputClosure f = B false ∪ B true)
    (hcl : ∀ i, closure (f '' G i) = B (sgn i))
    (hsym : ∀ b p, p ∈ B b → signReflect p ∈ B (!b))
    (hraw : ∀ p : Poly, Feasible m p ↔ ∃ x : P, polyVec (f x) = p)
    {S : Set P} (hS : S = robustLocus f ∨ S = maximalLocus f ∨ S = openLocus f)
    {x : P} (hx : x ∈ S) :
    ∃ i, IsOpen (G i) ∧ IsPathConnected (G i) ∧ G i ⊆ connectedComponentIn S x ∧
      (∀ p ∈ outputClosure f, ∀ η > 0, ∃ θ ∈ G i, profileDistance (f θ) p < η) ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ (f θ)) '' connectedComponentIn S x) = E m δ.val) := by
  obtain ⟨i,hi,hic,happrox,hinf⟩ :=
    general_component_consumer f G B sgn (fun i => (hc i).isConnected) ho hd hG hL hcl hsym hraw hS hx
  refine ⟨i,hi,hc i,hic,?_,hinf⟩
  intro p hp η hη
  obtain ⟨θ,hθ,he⟩ := happrox p hp (η/2) (by positivity)
  exact ⟨θ,hθ,profileDistance_lt_of_all_lt_half hη he⟩

/-- Zero-budget raw readout in its original two coefficient slots. -/
theorem zero_raw_range (p : Poly) :
    Feasible 0 p ↔ ∃ x : Coeff (2^0), polyVec x = p := by
  constructor
  · intro hp
    have hb : p.natDegree ≤ 1 := by simpa using hp.bound
    let x : Coeff (2^0) := fun i => p.coeff i
    refine ⟨x,?_⟩
    have hp' := p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_one] at hp'
    simpa [polyVec,x,Fin.sum_univ_two] using hp'.symm
  · rintro ⟨x,rfl⟩
    refine ⟨degreeLE ℝ 1,.start,?_⟩
    apply mem_degreeLE.mpr
    change (∑ i : Fin 2, C (x i) * X ^ (i : ℕ)).degree ≤ 1
    rw [Fin.sum_univ_two]
    norm_num
    compute_degree!

theorem zero_openLocus : openLocus (id : Coeff (2^0) → Coeff (2^0)) = univ := by
  ext x
  simp only [mem_univ,iff_true]
  intro U hU
  refine ⟨U,hU,?_⟩
  simp

theorem zero_all_loci :
    robustLocus (id : Coeff (2^0) → Coeff (2^0)) = univ ∧
    maximalLocus (id : Coeff (2^0) → Coeff (2^0)) = univ ∧
    openLocus (id : Coeff (2^0) → Coeff (2^0)) = univ := by
  have hr : robustLocus (id : Coeff (2^0) → Coeff (2^0)) = univ := by simp [robustLocus,zero_openLocus]
  have hm : maximalLocus (id : Coeff (2^0) → Coeff (2^0)) = univ := by
    have h := robust_subset_maximal (id : Coeff (2^0) → Coeff (2^0))
    rw [hr] at h
    exact Subset.antisymm (subset_univ _) h
  exact ⟨hr,hm,zero_openLocus⟩

theorem zero_budget_consumer (S : Set (Coeff (2^0)))
    (hS : S = robustLocus id ∨ S = maximalLocus id ∨ S = openLocus id)
    (x : Coeff (2^0)) :
    connectedComponentIn S x = univ ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ θ) '' connectedComponentIn S x) = E 0 δ.val) ∧
      (∀ p : Coeff (2^0), ∀ η > 0, ∃ θ ∈ connectedComponentIn S x, profileDistance θ p < η) := by
  have hU : S = univ := by
    rcases hS with rfl|rfl|rfl
    · exact zero_all_loci.1
    · exact zero_all_loci.2.1
    · exact zero_all_loci.2.2
  have hC : connectedComponentIn S x = univ := by
    rw [hU]
    exact isPathConnected_univ.isConnected.isPreconnected.connectedComponentIn (mem_univ _)
  refine ⟨hC,fun δ => ?_,fun p η hη => ?_⟩
  · rw [hC,image_univ]
    exact raw_inf_eq_E id zero_raw_range δ
  · refine ⟨p,by rw [hC]; trivial,profileDistance_lt_of_all_lt_half hη ?_⟩
    intro δ
    simp only [sub_self,abs_zero]
    positivity
end
end MF01.General
