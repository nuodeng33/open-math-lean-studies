import SupportPlane

/-! Openness and local constancy with the original continuous parameters retained. -/
open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {B : Type} [TopologicalSpace B]

variable (U : B → Submodule ℂ H)

/-- The parameter and an output in its response subspace. -/
abbrev Pts := {p : B × H // p.2 ∈ U p.1}

def out (p : Pts U) : H := p.val.2
def par (p : Pts U) : B := p.val.1
def fixedRow (b : B) (x : U b) : Pts U := ⟨(b,x.val),x.property⟩

theorem out_cont : Continuous (out U) := continuous_subtypeVal.snd
theorem par_cont : Continuous (par U) := continuous_subtypeVal.fst

theorem fixed_cont (b : B) : Continuous (fixedRow U b) :=
  (continuous_const.prodMk continuous_subtypeVal).subtype_mk _

omit [TopologicalSpace B] in
theorem in_row (p : Pts U) : out U p ∈ U (par U p) := p.property

omit [TopologicalSpace B] in
theorem row_le (b : B) : (U b : Set H) ⊆ range (out U) := fun x hx =>
  ⟨fixedRow U b ⟨x,hx⟩,rfl⟩

/-- A nearby parameter may lose some response directions, but cannot gain new ones. -/
def Upper : Prop := ∀ b, ∀ᶠ c in 𝓝 b, U c ≤ U b

theorem open_forces (hu : Upper U) {p : Pts U} (hp : p ∈ openLocus (out U))
    {b : B} (hy : out U p ∈ U b) : U b ≤ U (par U p) := by
  let S := {q : Pts U | U (par U q) ≤ U (par U p)}
  have hs : S ∈ 𝓝 p := (par_cont U).continuousAt (hu (par U p))
  obtain ⟨O,hO,hpO,hsub⟩ := mem_nhdsWithin.mp (hp S hs)
  apply Submodule.comap_subtype_eq_top.mp
  apply Submodule.eq_top_of_nonempty_interior'
  refine ⟨⟨out U p,hy⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [(hO.preimage (continuous_subtypeVal (p := fun y => y ∈ U b))).mem_nhds hpO]
      with y hy'
  obtain ⟨q,hq,eq⟩ := hsub ⟨hy',subset_closure (row_le U b y.property)⟩
  change y.val ∈ U (par U p)
  rw [← eq]
  exact hq (in_row U q)

theorem open_constant (hu : Upper U) {C : Set (Pts U)}
    (hC : IsConnected C) (hopen : C ⊆ openLocus (out U)) :
    ∃ b, out U '' C ⊆ (U b : Set H) := by
  let R (p : Pts U) := U (par U p)
  let : TopologicalSpace (Submodule ℂ H) := ⊥
  have : DiscreteTopology (Submodule ℂ H) := ⟨rfl⟩
  have hr : ContinuousOn R C := by
    intro p hp
    have h : R =ᶠ[𝓝[C] p] fun _ => R p := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((par_cont U).continuousAt (hu (par U p)))] with q hq hl
      change U (par U q) ≤ U (par U p) at hl
      exact le_antisymm hl (open_forces U hu (hopen hq) (hl (in_row U q)))
    exact continuousWithinAt_const.congr_of_eventuallyEq h rfl
  obtain ⟨p,hp⟩ := hC.nonempty
  refine ⟨par U p, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  change out U q ∈ R p
  rw [← hC.isPreconnected.constant hr hq hp]
  exact in_row U q

/-- Where all nearby incidence points have exactly the same response, the
output projection is open at every point above this neighborhood. -/
theorem open_local {p : Pts U} {O : Set H} (ho : IsOpen O) (hp : out U p ∈ O)
    (only : ∀ q : Pts U, out U q ∈ O → U (par U q) = U (par U p))
    (hclosed : IsClosed (U (par U p) : Set H)) :
    p ∈ openLocus (out U) := by
  intro W hw
  let x : U (par U p) := ⟨out U p, in_row U p⟩
  have h : fixedRow U (par U p) ⁻¹' W ∈ 𝓝 x :=
    (fixed_cont U _).continuousAt (show W ∈ 𝓝 (fixedRow U (par U p) x) from hw)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at h
  obtain ⟨G,hg,hsub⟩ := h
  apply mem_of_superset (inter_mem_nhdsWithin _ (inter_mem hg (ho.mem_nhds hp)))
  rintro y ⟨hyL,hy,hyO⟩
  have hm : y ∈ U (par U p) := by
    by_contra hnot
    obtain ⟨_,⟨hO,hN⟩,q,rfl⟩ :=
      mem_closure_iff.mp hyL (O ∩ (U (par U p) : Set H)ᶜ)
        (ho.inter hclosed.isOpen_compl) ⟨hyO,hnot⟩
    exact hN (show out U q ∈ U (par U p) from by rw [← only q hO]; exact in_row U q)
  exact ⟨fixedRow U _ ⟨y,hm⟩, hsub (show (⟨y,hm⟩ : U (par U p)).val ∈ G from hy),rfl⟩

def others (b : B) := range U \ {U b}

omit [TopologicalSpace B] in
theorem others_finite (hf : (range U).Finite) (b : B) : (others U b).Finite :=
  hf.sdiff

theorem clean_robust [FiniteDimensional ℂ H] (hf : (range U).Finite)
    (b : B) : fixedRow U b '' clean (U b) (others U b) ⊆ robustLocus (out U) := by
  rintro _ ⟨x,hx,rfl⟩
  let O : Set H := (⋃ W ∈ others U b, (W : Set H))ᶜ
  have ho : IsOpen O := ((others_finite U hf b).isClosed_biUnion
    fun W _ => W.isClosed_of_finiteDimensional).isOpen_compl
  have hp : out U (fixedRow U b x) ∈ O := by
    intro h
    obtain ⟨W,hw,hy⟩ := mem_iUnion₂.mp h
    exact (clean_iff x).mp hx W hw hy
  have he (q : Pts U) (hq : out U q ∈ O) : U (par U q) = U b := by
    by_contra hne
    exact hq (mem_iUnion₂.mpr ⟨U (par U q),⟨mem_range_self _,hne⟩,in_row U q⟩)
  refine interior_maximal ?_ (ho.preimage (out_cont U)) hp
  intro p h
  exact open_local U ho h (fun q hq => (he q hq).trans (he p h).symm)
    (U (par U p)).isClosed_of_finiteDimensional

end SupportChoice
