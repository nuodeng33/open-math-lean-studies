module

public import BCWire.Images
public import MatrixCertificates.MultiplicationClassifyResult

@[expose] public section

/-! Chapter 4 §§4.1–4.2. The unrestricted coefficient maps, the outputs with
nonzero leading coefficient and the three actual histories have the same
closed union in the Euclidean coefficient space. -/
namespace MultiplicationBudget.JointDensity
open Set Metric Polynomial BCScalar
noncomputable section

def exactOutputs : Set Coefficients := encode '' Classify32.dominantOutputs

def charts : Set Coefficients := AScalar.outputs ∪ outputs .B ∪ outputs .C

def allWeights : Set Coefficients := AScalar.rawImage ∪ BCWire.imageSet .B ∪ BCWire.imageSet .C

theorem exact_wire (s : Rank32.Shape) (t : Fin 35 → ℝ)
    (h : (Rank32.wire s (fun i => C (t i)) X).natDegree = 32) :
    BCScalar.coeffs (Rank32.wire s (fun i => C (t i)) X) ∈ exactOutputs := by
  let p := Rank32.wire s (fun i => C (t i)) X
  refine ⟨ABCCommon.vec 32 p, ⟨?_,s,t,fun _ => rfl⟩,rfl⟩
  change p.coeff 32 ≠ 0
  have hp : p.natDegree = 32 := h
  rw [← hp,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))

theorem charts_subset_exact : charts ⊆ exactOutputs := by
  rintro y ((⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩)
  · obtain ⟨hd,t,_,rfl⟩ := AScalar.path_iff_wire.mp hp
    exact exact_wire .square16 t hd
  · obtain ⟨hd,t,_,rfl⟩ := (BCWire.path_formula .B p).mp hp
    exact exact_wire .product20 t hd
  · obtain ⟨hd,t,_,rfl⟩ := (BCWire.path_formula .C p).mp hp
    exact exact_wire .product24 t hd

theorem exact_subset_weights : exactOutputs ⊆ allWeights := by
  rintro y ⟨v,⟨_,s,t,h⟩,rfl⟩
  rw [funext h]
  cases s with
  | square16 => exact Or.inl (Or.inl ⟨t,rfl⟩)
  | product20 => exact Or.inl (Or.inr ⟨t,rfl⟩)
  | product24 => exact Or.inr ⟨t,rfl⟩

theorem weights_closure : closure allWeights = closure charts := by
  simp only [allWeights,charts,closure_union,AScalar.closure_wire,AScalar.KA,BCWire.raw_closure]

theorem exact_closure : closure exactOutputs = closure charts :=
  le_antisymm ((closure_mono exact_subset_weights).trans_eq weights_closure)
    (closure_mono charts_subset_exact)

theorem encode_mem_exact_iff (x : Fin 33 → ℝ) :
    encode x ∈ closure exactOutputs ↔ x ∈ closure Classify32.dominantOutputs := by
  have h : encode '' closure Classify32.dominantOutputs = closure exactOutputs :=
    encode.toHomeomorph.image_closure _
  rw [← h]
  exact encode.injective.mem_set_image

theorem finite_union_distance {S T : Set Coefficients} (hs : S.Nonempty) (ht : T.Nonempty)
    (y : Coefficients) : infDist y (S ∪ T) = min (infDist y S) (infDist y T) := by
  refine le_antisymm (le_min (infDist_le_infDist_of_subset subset_union_left hs)
    (infDist_le_infDist_of_subset subset_union_right ht)) ?_
  apply (le_infDist (hs.mono subset_union_left)).mpr
  rintro z (hz | hz)
  · exact min_le_of_left_le (infDist_le_dist_of_mem hz)
  · exact min_le_of_right_le (infDist_le_dist_of_mem hz)

theorem raw_nonempty : AScalar.rawImage.Nonempty := ⟨_,0,rfl⟩

theorem three_distances (y : Coefficients) :
    infDist y (closure exactOutputs) =
      min (min (infDist y AScalar.KA) (infDist y (closure (outputs .B))))
        (infDist y (closure (outputs .C))) := by
  rw [exact_closure, ← weights_closure, infDist_closure]
  unfold allWeights
  rw [finite_union_distance (raw_nonempty.mono subset_union_left) (BCWire.nonempty_image .C),
      finite_union_distance raw_nonempty (BCWire.nonempty_image .B)]
  simp only [← AScalar.closure_wire, ← BCWire.raw_closure, infDist_closure]

theorem single_target_minimum (y : Coefficients) :
    infDist y (closure exactOutputs) =
      min (min (⨅ z : AScalar.Candidate, AScalar.score y z) (BCWire.value .B y))
        (BCWire.value .C y) := by
  rw [three_distances, ← AScalar.closure_wire, AScalar.wire_distance,
    distance_formula, distance_formula]
  rfl

theorem closed_iff_zero (s : Kind) (y : Coefficients) :
    y ∈ closure (outputs s) ↔ BCWire.value s y = 0 := by
  rw [← BCWire.raw_closure, mem_closure_iff_infDist_zero (BCWire.nonempty_image s),
    BCWire.raw_distance]

theorem lower_bound_near (x y : Coefficients)
    (h : dist x y < infDist x (closure exactOutputs) / 2) :
    infDist x (closure exactOutputs) / 2 < infDist y (closure exactOutputs) := by
  linarith [infDist_le_infDist_add_dist (x:=x) (y:=y) (s:=closure exactOutputs)]

#print axioms exactOutputs
#print axioms charts
#print axioms allWeights
#print axioms exact_wire
#print axioms charts_subset_exact
#print axioms exact_subset_weights
#print axioms weights_closure
#print axioms exact_closure
#print axioms encode_mem_exact_iff
#print axioms finite_union_distance
#print axioms raw_nonempty
#print axioms three_distances
#print axioms single_target_minimum
#print axioms closed_iff_zero
#print axioms lower_bound_near

end
end MultiplicationBudget.JointDensity
