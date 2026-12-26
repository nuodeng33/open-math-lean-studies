import SheetNonempty
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section

def ambientPatternSheet (m : ℕ) (p : SignPattern m) : Set (ChartAmbient m) :=
  ambientSheet m p.1 (extendSign p.2.1) (extendSign p.2.2)

def liftChartSet (m : ℕ) (U : Set (ChartAmbient m)) : Set (RawWeights m) :=
  Subtype.val '' ((rawChartHomeo m) ⁻¹' (Subtype.val ⁻¹' U))

theorem liftChartSet_open {m : ℕ} {U : Set (ChartAmbient m)} (ho : IsOpen U) :
    IsOpen (liftChartSet m U) :=
  (fullDegree_open m).isOpenMap_subtypeVal _ (ho.preimage continuous_subtypeVal
    |>.preimage (rawChartHomeo m).continuous)

theorem liftChartSet_path {m : ℕ} {U : Set (ChartAmbient m)} (hc : IsPathConnected U)
    (hU : U⊆chartDomain m) : IsPathConnected (liftChartSet m U) :=
  ((rawChartHomeo m).isPathConnected_preimage.mpr (hc.preimage_coe hU)).image continuous_subtypeVal

lemma liftChartSet_mono {m : ℕ} {U V : Set (ChartAmbient m)} (h : U⊆V) :
    liftChartSet m U ⊆ liftChartSet m V := image_mono (preimage_mono (preimage_mono h))

theorem liftChartSet_dense {m : ℕ} {U V : Set (ChartAmbient m)}
    (hV : V⊆chartDomain m) (hd : U⊆closure V) :
    liftChartSet m U ⊆ closure (liftChartSet m V) := by
  rintro w ⟨z,hz,rfl⟩
  have hz' : ((rawChartHomeo m z).val) ∈ closure V := hd hz
  have h1 : rawChartHomeo m z ∈ closure (Subtype.val ⁻¹' V : Set (chartDomain m)) := by
    rw [closure_subtype,Subtype.image_preimage_coe,inter_eq_right.mpr hV]
    exact hz'
  have h2 : z∈closure ((rawChartHomeo m) ⁻¹' (Subtype.val ⁻¹' V)) := by
    rw [←(rawChartHomeo m).preimage_closure]
    exact h1
  exact closure_subtype.mp h2

theorem patternSheet_lift (m : ℕ) (p : SignPattern m) :
    patternSheet m p = liftChartSet m (ambientPatternSheet m p) :=
  rawSignSheet_chart_image m p.1 _ _

theorem actual_ambient_good_consumer {m : ℕ} (hm : 1≤m)
    (U : SignPattern m → Set (ChartAmbient m))
    (hsub : ∀ p, U p ⊆ ambientPatternSheet m p)
    (hd : ∀ p, ambientPatternSheet m p ⊆ closure (U p))
    (ho : ∀ p, IsOpen (U p)) (hc : ∀ p, IsPathConnected (U p))
    (hr : ∀ p, liftChartSet m (U p) ⊆ robustLocus (rawMap m))
    {S : Set (RawWeights m)}
    (hS : S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x : RawWeights m} (hx : x∈S) :
    ∃ p, IsOpen (liftChartSet m (U p)) ∧ IsPathConnected (liftChartSet m (U p)) ∧
      liftChartSet m (U p) ⊆ connectedComponentIn S x ∧
      (∀ y ∈ outputClosure (rawMap m), ∀ η>0, ∃ θ∈liftChartSet m (U p),
        profileDistance (rawMap m θ) y < η) ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn S x) = E m δ.val) := by
  have hU : ∀ p, U p⊆chartDomain m := fun p => (hsub p).trans
    (ambientSheet_subset_domain m p.1 _ _)
  apply actual_good_cells_consumer hm (fun p => liftChartSet m (U p)) _ _ _ _ hr hS hx
  · intro p
    rw [patternSheet_lift]
    exact liftChartSet_mono (hsub p)
  · intro p
    rw [patternSheet_lift]
    exact liftChartSet_dense (hU p) (hd p)
  · exact fun p => liftChartSet_open (ho p)
  · exact fun p => liftChartSet_path (hc p) (hU p)

end
end MF01.General
