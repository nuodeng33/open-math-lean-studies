import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-! Continuous selection from countably many disjoint moving labels. -/

namespace PeriodPath
open Set Topology

variable {I : Type*} [Countable I]

theorem interior_piece (D : I → Set ℝ) (closed : ∀ i, IsClosed (D i))
    (cover : ∀ x, ∃ i, x ∈ D i)
    (unique : ∀ {x i j}, x ∈ D i → x ∈ D j → i = j) :
    ∀ x, ∃ i, x ∈ interior (D i) := by
  classical
  let F : Set ℝ := (⋃ i, interior (D i))ᶜ
  have hF : IsClosed F := (isOpen_iUnion (fun i => isOpen_interior (s := D i))).isClosed_compl
  by_contra hn
  have hne : Nonempty F := by
    push Not at hn
    obtain ⟨x,hx⟩ := hn
    exact ⟨⟨x,fun h => by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hx i hi⟩⟩
  have hloc : LocallyCompactSpace F := hF.locallyCompactSpace
  let E : I → Set F := fun i => Subtype.val ⁻¹' D i
  have eclosed (i : I) : IsClosed (E i) := (closed i).preimage continuous_subtypeVal
  have ecover : ⋃ i, E i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hx⟩ := cover x.val
    exact mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed eclosed ecover
  obtain ⟨O,hO,hopen,hxO⟩ := mem_interior.mp hx
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp hopen
  have hxU : x.val ∈ U := show x ∈ (Subtype.val : F → ℝ) ⁻¹' U by rw [hpre]; exact hxO
  have inner (y : ℝ) (hy : y ∈ U) (hyF : y ∈ F) : y ∈ D i := by
    apply hO (a := (⟨y,hyF⟩ : F))
    rw [← hpre]
    exact hy
  obtain ⟨l,r,hxI,hIU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hxU)
  have hsmall : Ioo l r ⊆ D i := by
    intro y hy
    by_contra hnot
    obtain ⟨j,hj⟩ := cover y
    have hji : j ≠ i := fun he => hnot (he ▸ hj)
    have hxj : x.val ∉ interior (D j) := fun h => x.property (mem_iUnion.mpr ⟨j,h⟩)
    obtain ⟨z,hz,hzj,hzn⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo
      (D j) (interior (D j))ᶜ (closed j) isOpen_interior.isClosed_compl
      (fun p _ => by
        by_cases h : p ∈ interior (D j)
        · exact Or.inl (interior_subset h)
        · exact Or.inr h) ⟨y,hy,hj⟩ ⟨x.val,hxI,hxj⟩
    have hzF : z ∈ F := by
      intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      have e : k = j := unique (interior_subset hk) hzj
      exact hzn (e ▸ hk)
    exact hji (unique hzj (inner z (hIU hz) hzF))
  exact x.property (mem_iUnion.mpr ⟨i,mem_interior.mpr ⟨_,hsmall,isOpen_Ioo,hxI⟩⟩)

theorem choose_label {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (a : I → unitInterval → Z) (ha : ∀ i, Continuous (a i))
    (sep : ∀ t, Function.Injective fun i => a i t)
    (s : unitInterval → Z) (hs : Continuous s)
    (fits : ∀ t, ∃ i, s t = a i t) :
    ∃ i, ∀ t, s t = a i t := by
  let f : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hf : Continuous f := continuous_projIcc
  let D : I → Set ℝ := fun i => {x | s (f x) = a i (f x)}
  have hD (i : I) : IsClosed (D i) := isClosed_eq (hs.comp hf) ((ha i).comp hf)
  have hsep {x i j} (hi : x ∈ D i) (hj : x ∈ D j) : i = j :=
    sep (f x) ((Eq.symm hi).trans hj)
  have hO (i : I) : IsOpen (D i) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨j,hj⟩ := interior_piece D hD (fun y => fits (f y)) hsep x
    have e := hsep (interior_subset hj) hx
    exact ⟨interior (D i),interior_subset,isOpen_interior,e ▸ hj⟩
  obtain ⟨i,hi⟩ := fits 0
  have eq (t : unitInterval) : f t = t := Set.projIcc_of_mem zero_le_one t.property
  have hop : IsOpen {t | s t = a i t} := by
    have e : {t | s t = a i t} = (Subtype.val : unitInterval → ℝ) ⁻¹' D i := by
      ext t
      change (s t = a i t) ↔ s (f t) = a i (f t)
      rw [eq]
    rw [e]
    exact (hO i).preimage continuous_subtypeVal
  have hc : IsClopen {t | s t = a i t} := ⟨isClosed_eq hs (ha i),hop⟩
  refine ⟨i,fun t => ?_⟩
  change t ∈ {x | s x = a i x}
  rw [hc.eq_univ ⟨0,hi⟩]
  exact mem_univ t

end PeriodPath
