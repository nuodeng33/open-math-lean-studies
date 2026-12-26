import PairRows.Main

/-! Chapter 4 §4.1. The product subspace and its six coordinates modulo
the old space. This includes singular prefixes with h = 0. -/
namespace MultiplicationBudget.SixRows
open Polynomial ABCCommon
noncomputable section

variable (p : Base)

def products : Space ℝ :=
  Submodule.span ℝ {Y | ∃ F ∈ U p, ∃ G ∈ U p, Y = F*G}

lemma product_mem {F G : ℝ[X]} (hf : F ∈ U p) (hg : G ∈ U p) :
    F * G ∈ products p :=
  Submodule.subset_span ⟨F,hf,G,hg,rfl⟩

lemma cubic_mem : X^3 ∈ products p := by
  rw [show (X : ℝ[X])^3 = X^2 * X by ring]
  exact product_mem p (E_le_U p x2E) (E_le_U p xE)

lemma old_le : V p ≤ products p := by
  have hl := E_le_U p (L_mem p)
  have hu : U p ≤ products p := by
    intro A h
    simpa using product_mem p h (E_le_U p oneE)
  refine extendRow ?_ hu
  exact (products p).sub_mem (product_mem p (H_mem p) hl)
    ((products p).add_mem ((products p).add_mem
      (cMul _ (product_mem p hl (E_le_U p x2E)))
      (cMul _ (product_mem p hl (E_le_U p xE)))) (cMul _ (cubic_mem p)))

def lin : (Fin 6 → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun := basisRows p
  map_add' a b := by simp [basisRows]; ring
  map_smul' r a := by simp [basisRows, smul_eq_C_mul]; ring

lemma row_mem (v : Fin 6 → ℝ) : basisRows p v ∈ products p := by
  have hl := E_le_U p (L_mem p)
  have hh := H_mem p
  have hx := E_le_U p xE
  have hs := E_le_U p x2E
  unfold basisRows
  rw [sq (H p)]
  exact (products p).add_mem ((products p).add_mem ((products p).add_mem
    ((products p).add_mem ((products p).add_mem
      (cMul _ (product_mem p hh hh)) (cMul _ (product_mem p hh hs)))
      (cMul _ (product_mem p hh hx))) (cMul _ (product_mem p hl hs)))
      (cMul _ (product_mem p hl hx))) (cMul _ (cubic_mem p))

lemma operand_const {F : ℝ[X]} (hf : F ∈ U p) :
    ∃ a c, F = operand p a + C c := by
  obtain ⟨u,hu,a,rfl⟩ := splitRow hf
  obtain ⟨v,hv,b,rfl⟩ := splitRow hu
  obtain ⟨w,hw,c,rfl⟩ := splitRow hv
  obtain ⟨d,e,rfl⟩ := Submodule.mem_span_pair.mp hw
  refine ⟨![a,b,c-b*p 0,e-b*p 1],d,?_⟩
  simp [operand,L,quart,smul_eq_C_mul]
  ring

lemma any_square {F : ℝ[X]} (hf : F ∈ U p) :
    F^2 ∈ V p ⊔ LinearMap.range (lin p) := by
  obtain ⟨v,c,rfl⟩ := operand_const p hf
  have h := (V p).add_mem ((V p).add_mem (square_mem p v)
      (cMul (2*c) (U_le_V p (operand_mem p v))))
      (const_mem (E_le_V p oneE) (c^2))
  refine Submodule.mem_sup.mpr ⟨_,h,basisRows p (q p v),⟨q p v,rfl⟩,?_⟩
  simp [map_ofNat]
  ring

theorem products_eq : products p = V p ⊔ LinearMap.range (lin p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro Y ⟨F,hf,G,hg,rfl⟩
    let W := V p ⊔ LinearMap.range (lin p)
    have h : C ((2:ℝ)⁻¹) * ((F+G)^2 - F^2 - G^2) ∈ W :=
      cMul _ (W.sub_mem (W.sub_mem (any_square p ((U p).add_mem hf hg))
        (any_square p hf)) (any_square p hg))
    rw [show C ((2:ℝ)⁻¹) * ((F+G)^2 - F^2 - G^2) = F*G by
      rw [show (F+G)^2 - F^2 - G^2 = C 2 * (F*G) by simp [map_ofNat];ring,
        ←mul_assoc, ←map_mul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),map_one,one_mul]] at h
    exact h
  refine sup_le (old_le p) ?_
  rintro Y ⟨v,rfl⟩
  exact row_mem p v

lemma read_mod {Y : ℝ[X]} {v : Fin 6 → ℝ} (h : Y - basisRows p v ∈ V p) :
    restoreRows p Y = (0,v) := by
  apply restore_unique
  simpa [writeRows,remainderRows] using h

/-- Each product combination has a unique coefficient tuple modulo V, and
every tuple is realized by its six-row representative. -/
theorem six_coordinates (Y : ℝ[X]) :
    Y ∈ products p ↔ ∃! v : Fin 6 → ℝ, Y - basisRows p v ∈ V p := by
  constructor
  · rw [products_eq,Submodule.mem_sup]
    rintro ⟨f,hf,g,⟨v,rfl⟩,rfl⟩
    have hv : f + lin p v - basisRows p v ∈ V p := by
      change f + basisRows p v - basisRows p v ∈ V p
      rwa [add_sub_cancel_right]
    refine ⟨v,hv,fun w hw => ?_⟩
    exact congrArg Prod.snd ((read_mod p hw).symm.trans (read_mod p hv))
  rintro ⟨v,hv,_⟩
  simpa using (products p).add_mem (old_le p hv) (row_mem p v)

def oldLin : Auxiliary →ₗ[ℝ] ℝ[X] where
  toFun := writeAux p
  map_add' a b := by simp [writeAux];ring
  map_smul' r a := by simp [writeAux,smul_eq_C_mul];ring

def twelveLin : Auxiliary × (Fin 6 → ℝ) →ₗ[ℝ] ℝ[X] :=
  (oldLin p).comp (LinearMap.fst ℝ _ _) + (lin p).comp (LinearMap.snd ℝ _ _)

theorem twelve_injective : Function.Injective (twelveLin p) := by
  rintro ⟨a,v⟩ ⟨b,w⟩ h
  change writeAux p a + basisRows p v = writeAux p b + basisRows p w at h
  have he : (restoreEquiv p) ((0,v),a) = (restoreEquiv p) ((0,w),b) := by
    apply Subtype.ext
    simpa [restoreEquiv,writeRows,remainderRows,add_comm] using h
  have hx := (restoreEquiv p).injective he
  exact Prod.ext (congrArg Prod.snd hx) (congrArg (fun z => z.1.2) hx)

theorem twelve_range : LinearMap.range (twelveLin p) = products p := by
  rw [products_eq]
  ext Y
  rw [LinearMap.mem_range,Submodule.mem_sup]
  constructor
  · rintro ⟨⟨a,v⟩,rfl⟩
    exact ⟨_,old_mem p a,_,⟨v,rfl⟩,rfl⟩
  rintro ⟨A,hA,B,⟨v,rfl⟩,rfl⟩
  obtain ⟨a,rfl⟩ := aux_exists hA
  exact ⟨(a,v),rfl⟩

theorem products_finrank : Module.finrank ℝ (products p) = 12 := by
  rw [← twelve_range, LinearMap.finrank_range_of_inj (twelve_injective p)]
  simp [Auxiliary,Module.finrank_prod]

theorem old_finrank : Module.finrank ℝ (V p) = 6 := by
  have hr : LinearMap.range (oldLin p) = V p := by
    ext y
    exact ⟨by rintro ⟨v,rfl⟩;exact old_mem p v,aux_exists⟩
  have hi : Function.Injective (oldLin p) := by
    intro v w h
    have ht : twelveLin p (v,0) = twelveLin p (w,0) :=
      congrArg (fun f => f + lin p 0) h
    exact congrArg Prod.fst (twelve_injective p ht)
  rw [←hr,LinearMap.finrank_range_of_inj hi]
  simp [Auxiliary]

#print axioms products
#print axioms product_mem
#print axioms cubic_mem
#print axioms old_le
#print axioms lin
#print axioms row_mem
#print axioms operand_const
#print axioms any_square
#print axioms products_eq
#print axioms read_mod
#print axioms six_coordinates
#print axioms oldLin
#print axioms twelveLin
#print axioms twelve_injective
#print axioms twelve_range
#print axioms products_finrank
#print axioms old_finrank
end
end MultiplicationBudget.SixRows
