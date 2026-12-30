import KSFullComposition

namespace KSTower.Pair
open Finset
variable {ι R : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable (D : Pair R) {ℓ : ι → ℕ} {k : ℕ} {A T : Matrix ι ι R}

theorem chooseJoint {C : Corners D ι} (hc : C.supported A) (h₁ : weight ℓ 1 A) (hp : (D.blocks ι).primary A) :
    ∃ H, C.supported H ∧ H ∈ (D.blocks ι).zero ∧ weight ℓ 1 H ∧
       (D.blocks ι).joint (A + (D.blocks ι).d H) := by
  obtain ⟨u,hu,h⟩ := (D.blocks ι).pick A hp
  have h0 : layer ℓ 1 u ∈ (D.blocks ι).zero := layer_mem D.zero hu _ _
  refine ⟨C.cut (layer ℓ 1 u), C.always _, C.cutZero h0, C.weightCut (pureLayer _ _ _),
     (D.blocks ι).normalized _ _ hp (C.cutZero h0) ?_⟩
  rw [C.cut_dd h0]
  refine Eq.trans (congrArg C.cut ?_) (Corners.take_delta hc (Or.inr hp.1))
  change D.d.mapMatrix (D.δ.mapMatrix (layer ℓ 1 u)) = D.δ.mapMatrix A
  change D.d.mapMatrix (D.δ.mapMatrix u) = D.δ.mapMatrix A at h
  rw [map_layer,map_layer,h,layer_exact (h₁.mapBy D.δ)]

theorem bianchiOrder (ha : A ∈ (D.blocks ι).one) (ho : order ℓ 1 A)
    (hc : order ℓ k ((D.blocks ι).curvature A)) :
    order ℓ (k+1) ((D.blocks ι).d ((D.blocks ι).curvature A)) := by
  rw [(D.blocks ι).bianchi _ ha]
  exact (hc.mul ho).sub ((ho.mul hc).mono (by omega))

theorem correctOne {Y : Matrix ι ι R} (hy : Y ∈ (D.blocks ι).two)
    (hd : ∃ V, (D.blocks ι).δ V = Y)
    (ho : order ℓ k Y) (hc : order ℓ (k+1) ((D.blocks ι).d Y)) :
    ∃ B, B ∈ (D.blocks ι).zero ∧ weight ℓ k B ∧
      order ℓ (k+1) (Y - (D.blocks ι).d ((D.blocks ι).δ B)) := by
  obtain ⟨V,hV⟩ := hd
  have cl : (D.blocks ι).d (layer ℓ k Y) = 0 := by
    change D.d.mapMatrix (layer ℓ k Y) = _
    rw [map_layer]
    ext i j
    simp only [layer, Matrix.of_apply,Matrix.zero_apply]
    split
    · exact hc i j (by omega)
    · rfl
  have de : (D.blocks ι).δ (layer ℓ k V) = layer ℓ k Y :=
    (map_layer _ _ _ _).trans (congrArg (layer ℓ k) hV)
  obtain ⟨U,hU,e⟩ := (D.blocks ι).fromDelta (layer_mem D.two hy ℓ k) cl ⟨_,de⟩
  refine ⟨layer ℓ k U, layer_mem D.zero hU _ _,pureLayer _ _ _,?_⟩
  change order ℓ (k+1) (Y - D.d.mapMatrix (D.δ.mapMatrix (layer ℓ k U)))
  change D.d.mapMatrix (D.δ.mapMatrix U) = layer ℓ k Y at e
  rw [map_layer,map_layer,e,layer_exact (pureLayer _ _ _)]
  intro i j hi
  simp only [Matrix.sub_apply,layer,Matrix.of_apply]
  split
  · exact sub_self _
  · rw [ho i j (by omega),sub_zero]

theorem improve {C : Corners D ι} (hs : C.supported A) (hk : 2 ≤ k) (ha : A ∈ (D.blocks ι).one) (ho : order ℓ 1 A)
    (hc : order ℓ k ((D.blocks ι).curvature A))
    (he : ∃ B, (D.blocks ι).δ B = (D.blocks ι).curvature A) :
    ∃ V, C.supported V ∧ V ∈ (D.blocks ι).zero ∧ weight ℓ k V ∧
      order ℓ (k+1) ((D.blocks ι).curvature (A - (D.blocks ι).δ V)) := by
  have h := D.bianchiOrder ha ho hc
  obtain ⟨V,hV,w,c⟩ := D.correctOne ((D.blocks ι).curvatureType _ ha) he hc h
  refine ⟨C.cut V,C.always _,C.cutZero hV,C.weightCut w,?_⟩
  have m : order ℓ k ((D.blocks ι).δ (C.cut V)) := (C.weightCut w).ord.mapBy D.δ
  have v := C.orderCut c
  have f : C.cut ((D.blocks ι).curvature A) = (D.blocks ι).curvature A := Corners.curvature hs ha
  rw [map_sub,f,←C.cut_dd hV] at v
  rw [(D.blocks ι).step]
  exact ((v.sub ((ho.mul m).mono (by omega))).sub (m.mul ho)).add
       ((m.mul m).mono (by omega))

end KSTower.Pair
