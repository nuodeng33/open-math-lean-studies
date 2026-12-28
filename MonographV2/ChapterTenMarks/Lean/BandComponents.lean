import BandSets
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Filter Topology
noncomputable section
open Classical
variable {X I : Type*} [TopologicalSpace X]

theorem component_subtype_eq_iff (U : Set X) (hU : IsClopen U) (a b : U) :
    ConnectedComponents.mk a = ConnectedComponents.mk b ↔
      ConnectedComponents.mk a.val=ConnectedComponents.mk b.val := by
  rw [ConnectedComponents.coe_eq_coe,ConnectedComponents.coe_eq_coe]
  have ha := (hU.connectedComponentIn_eq a.property).symm.trans (connectedComponentIn_eq_image a.property)
  have hb := (hU.connectedComponentIn_eq b.property).symm.trans (connectedComponentIn_eq_image b.property)
  rw [ha,hb]
  exact ⟨congrArg (Subtype.val '' ·), fun h => Set.image_injective.mpr Subtype.val_injective h⟩

def componentInclusion (U : Set X) (hU : IsClopen U) :
    ConnectedComponents U → ConnectedComponents X :=
  Quotient.lift (fun a : U => ConnectedComponents.mk a.val) fun a b h =>
    (component_subtype_eq_iff U hU a b).mp (Quotient.sound h)

def components_partition (U : I → Set X) (hU : ∀ i,IsClopen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hc : ⋃ i,U i=univ) :
    ConnectedComponents X ≃ Σ i,ConnectedComponents (U i) := by
  let F : (Σ i,ConnectedComponents (U i))→ConnectedComponents X :=
    fun a=>componentInclusion (U a.1) (hU a.1) a.2
  have surj : Function.Surjective F := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      have hx : x∈⋃ i,U i := by rw [hc];simp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨⟨i,ConnectedComponents.mk ⟨x,hi⟩⟩,rfl⟩
  have inj : Function.Injective F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        change ConnectedComponents.mk x.val=ConnectedComponents.mk y.val at he
        have hcc := ConnectedComponents.coe_eq_coe.mp he
        have hmem : y.val∈connectedComponent x.val := by rw [hcc];exact mem_connectedComponent
        have hY : y.val∈U i := (hU i).connectedComponent_subset x.property hmem
        have hij : i=j := by
          by_contra hn
          exact Set.disjoint_left.mp (hd hn) hY y.property
        subst j
        have he' := (component_subtype_eq_iff _ (hU i) x y).mpr he
        exact congrArg (Sigma.mk i) he'
  exact (Equiv.ofBijective F ⟨inj,surj⟩).symm

variable {C : Type*} [TopologicalSpace C]
def relativeBand (f : Fin 35→C→ℝ) (k : BandIndex) : Set (complement f) := Subtype.val ⁻¹' bandSet f k

theorem relative_open (f : Fin 35→C→ℝ) (hf : ∀ i,Continuous (f i)) (k : BandIndex) :
    IsOpen (relativeBand f k) := (band_open f hf k).preimage continuous_subtypeVal
theorem relative_disjoint (f : Fin 35→C→ℝ) :
    Pairwise (Function.onFun Disjoint (relativeBand f)) := fun _ _ he => (band_disjoint f he).preimage _
theorem relative_cover (f : Fin 35→C→ℝ) : ⋃ k,relativeBand f k=univ := by
  apply iUnion_eq_univ_iff.mpr
  intro p
  have h : p.val∈⋃ k,bandSet f k := by rw [band_covers];exact p.property
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact ⟨k,hk⟩
theorem relative_clopen (f : Fin 35→C→ℝ) (hf : ∀ i,Continuous (f i)) (k : BandIndex) :
    IsClopen (relativeBand f k) := by
  let V := ⋃ j:{j:BandIndex // j≠k},relativeBand f j.val
  apply isClopen_of_disjoint_cover_open (b:=V)
  · intro x _
    obtain ⟨j,hx⟩ := iUnion_eq_univ_iff.mp (relative_cover f) x
    by_cases h : j=k
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hx⟩)
  · exact relative_open f hf k
  · exact isOpen_iUnion (fun j=>relative_open f hf j.val)
  · exact Set.disjoint_left.mpr fun x hx hy=>by
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (relative_disjoint f j.property.symm) hx hj
def relativeHomeomorph (f : Fin 35→C→ℝ) (k : BandIndex) :
    relativeBand f k ≃ₜ bandSet f k :=
  ⟨⟨fun x=>⟨x.val.val,x.property⟩,fun y=>⟨⟨y.val,band_avoids f k y.property⟩,y.property⟩,fun _=>rfl,fun _=>rfl⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _,
    (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩

def band_components_equiv (f : Fin 35→C→ℝ) (hf : ∀ i,Continuous (f i)) :
    ConnectedComponents (complement f) ≃ Σ k : BandIndex,ConnectedComponents (relativeBand f k) :=
  components_partition (relativeBand f) (relative_clopen f hf) (relative_disjoint f) (relative_cover f)

#print axioms components_partition
#print axioms band_components_equiv
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
