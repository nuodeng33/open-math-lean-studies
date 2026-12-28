import CapPartition
import BandComponents
namespace Chapter10.WeakJacobian.Paper.Pert.Cylinder
open Set Filter Topology
noncomputable section
open Classical
variable {ι : Type*}
def liftedDomain (r:ℝ) (A:ι→Set (C×ℝ)) (n s:ι) : Set Slice3 :=
  ⋃ i,liftPart r A n s i
def relativeLift (r:ℝ) (A:ι→Set (C×ℝ)) (n s i:ι) :
    Set (liftedDomain r A n s) := {x | x.val ∈ liftPart r A n s i}
theorem liftedDomain_subset_sphere (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s:ι) :
    liftedDomain r A n s ⊆ sphere r := by
  rw [liftedDomain,liftPart_cover]
  intro x hx
  rw [sphere_split r hr]
  rcases hx with ⟨p,_,rfl⟩|hx
  · exact Or.inl (forward_mem r hr p)
  · exact Or.inr hx
theorem relativeLift_open (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s i:ι)
    (hA:IsOpen (A i)) (M:ℝ)
    (hn:∀ p, M<p.2→p∈A n) (hs:∀ p, M< -p.2→p∈A s) :
    IsOpen (relativeLift r A n s i) := by
  let incl : liftedDomain r A n s → sphere r :=
    fun x => ⟨x.val,liftedDomain_subset_sphere r hr A n s x.property⟩
  have h := liftPart_open r hr A n s i hA M hn hs
  exact h.preimage (f:=incl) (continuous_subtypeVal.subtype_mk _)
theorem relativeLift_cover (r:ℝ) (A:ι→Set (C×ℝ)) (n s:ι) :
    ⋃ i,relativeLift r A n s i = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  exact ⟨i,hi⟩
theorem relativeLift_disjoint (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s:ι)
    (hns:n≠s) (hd:Pairwise (Function.onFun Disjoint A)) :
    Pairwise (Function.onFun Disjoint (relativeLift r A n s)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact Set.disjoint_left.mp (liftPart_partition r hr A n s hns hd ne) hi hj
theorem relativeLift_clopen (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s i:ι)
    (hns:n≠s) (hd:Pairwise (Function.onFun Disjoint A)) (hA:∀ i,IsOpen (A i))
    (M:ℝ) (hn:∀ p, M<p.2→p∈A n) (hs:∀ p, M< -p.2→p∈A s) :
    IsClopen (relativeLift r A n s i) := by
  have op (j:ι):IsOpen (relativeLift r A n s j):=relativeLift_open r hr A n s j (hA j) M hn hs
  refine ⟨?_,op i⟩
  apply isOpen_compl_iff.mp
  have ee : (relativeLift r A n s i)ᶜ = ⋃ j : {j:ι // j≠i},relativeLift r A n s j.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp x.property
      have hj' : x∈relativeLift r A n s j:=hj
      have ne : j≠i:=fun e=>hx (e ▸ hj')
      exact mem_iUnion.mpr ⟨⟨j,ne⟩,hj'⟩
    · intro hx hi
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact Set.disjoint_left.mp (relativeLift_disjoint r hr A n s hns hd j.property) hj hi
  rw [ee]
  exact isOpen_iUnion (fun j => op j.val)
theorem relativeLift_connected (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s i:ι)
    (hA:IsConnected (A i)) (M:ℝ) (hn:∀ p,M<p.2→p∈A n) (hs:∀ p,M< -p.2→p∈A s) :
    IsConnected (relativeLift r A n s i) := by
  have h := liftPart_connected r hr A n s i hA M hn hs
  let F : liftPart r A n s i → liftedDomain r A n s := fun x => ⟨x.val,mem_iUnion.mpr ⟨i,x.property⟩⟩
  have cf : Continuous F := continuous_subtypeVal.subtype_mk _
  have : ConnectedSpace (liftPart r A n s i) := isConnected_iff_connectedSpace.mp h
  have eq : range F=relativeLift r A n s i := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  rw [←eq]
  exact isConnected_range cf
def lifted_component_equiv (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s:ι)
    (hns:n≠s) (hd:Pairwise (Function.onFun Disjoint A)) (hA:∀ i,IsOpen (A i))
    (hc:∀ i,IsConnected (A i)) (M:ℝ) (hn:∀ p,M<p.2→p∈A n) (hs:∀ p,M< -p.2→p∈A s) :
    ConnectedComponents (liftedDomain r A n s) ≃ ι :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (fun i=>relativeLift_clopen r hr A n s i hns hd hA M hn hs)
    (relativeLift_disjoint r hr A n s hns hd) (relativeLift_cover r A n s)
    (fun i => relativeLift_connected r hr A n s i (hc i) M hn hs)
#print axioms lifted_component_equiv
#print axioms relativeLift_clopen
end
end Chapter10.WeakJacobian.Paper.Pert.Cylinder
