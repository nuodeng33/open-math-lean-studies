import ProbeTopology

noncomputable section
namespace ThreeTests
open Matrix Set
open scoped Matrix.Norms.Elementwise
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type*) := (cone ι) × (exposed ι)
def output (q : Space ι) := q.1.val * q.2.val

theorem homeSlice (A : Sq ι) (h : A.PosDef) : IsOpenMap (fun X => A * X) := by
  intro s hs
  have hp : IsUnit A.det := (isUnit_iff_isUnit_det _).mp h.isUnit
  have he : (fun X => A*X) '' s = (fun X => A⁻¹*X) ⁻¹' s := by
    ext Y
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      simpa [←mul_assoc,Matrix.nonsing_inv_mul A hp] using hZ
    · intro hY
      exact ⟨A⁻¹*Y,hY,by change A*(A⁻¹*Y) = Y; rw [←mul_assoc,Matrix.mul_nonsing_inv A hp,one_mul]⟩
  rw [he]
  exact hs.preimage (by fun_prop)

omit [DecidableEq ι] in
theorem outputContinuous : Continuous (output (ι:=ι)) := by
  unfold output
  fun_prop

theorem outputOpen : IsOpenMap (output (ι:=ι)) := by
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨A,Y⟩,hs',rfl⟩
  let fibre := (fun X : exposed ι => (A,X)) ⁻¹' s
  have ho : IsOpen fibre := hs.preimage (by fun_prop)
  refine ⟨(fun X => A.val*X) '' (Subtype.val '' fibre),?_,?_,?_⟩
  · rintro _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
    exact ⟨(A,Z),hZ,rfl⟩
  · exact homeSlice _ A.property _ ((exposedOpen.isOpenMap_subtypeVal) _ ho)
  · exact ⟨_,⟨Y,hs',rfl⟩,rfl⟩

theorem inside {A X : Sq ι} (ha : A.PosDef) (hx : ¬blind A X) : X ∈ range output := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).mp ha.isUnit
  refine ⟨(⟨A⁻¹,ha.inv⟩,⟨A*X,hx⟩),?_⟩
  change A⁻¹*(A*X) = X
  rw [←mul_assoc,nonsing_inv_mul _ hu,one_mul]

theorem rangeCover {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w) :
    {X : Sq ι | X ≠ 0} ⊆ range output := by
  intro X hx
  by_cases h1 : blind 1 X
  · by_cases hD : blind (second w) X
    · exact inside (thirdPositive a b) (fun h => hx (triple hab hca hcb w hw X h1 hD h))
    · exact inside (secondPositive w) hD
  · exact inside PosDef.one h1

theorem spaceConnected {a b : ι} (hab : a ≠ b) : ConnectedSpace (Space ι) := by
  have : ConnectedSpace (cone ι) := isConnected_iff_connectedSpace.mp coneConnected
  have : ConnectedSpace (exposed ι) := isConnected_iff_connectedSpace.mp (exposedConnected hab)
  unfold Space
  infer_instance

end ThreeTests
