import SignRestrict481

/-! A path of translated origins inside a compact convex coordinate set.
The support of every member of the homotopy lies inside its inverse image. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

set_option maxHeartbeats 900000
namespace SignComparison
variable {X : Type} [TopologicalSpace X]

abbrev ambient (B : Set X) := TopPair.ofSubset (X := TopCat.of X) B

def pointInc (B : Set X) (x : X) (hx : x ∉ B) : ambient B ⟶ ambient {x}ᶜ :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun y hy he => hx ((show y = x from he) ▸ hy))

variable [T2Space X]

theorem compact_compare (φ : OpenPartialHomeomorph X SignModel)
    (K : Set SignModel) (hk : IsCompact K) (hv : Convex ℝ K) (ht : K ⊆ φ.target)
    {x y : X} (hx : x ∈ φ.source) (hy : y ∈ φ.source) (ha : φ x ∈ K) (hb : φ y ∈ K)
    (h₀ : x ∉ (φ.symm '' K)ᶜ) (h₁ : y ∉ (φ.symm '' K)ᶜ) :
    hom25 (pointInc _ x h₀) ≫ (centeredChart φ x hx).hom =
    hom25 (pointInc _ y h₁) ≫ (centeredChart φ y hy).hom := by
  have hl : IsClosed (φ.symm '' K) :=
    (hk.image_of_continuousOn (φ.symm.continuousOn.mono ht)).isClosed
  have hs : φ.symm '' K ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (ht hz)
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset intOp
    (X := TopCat.of X) φ.open_source hl hs 25
  let e := TopPair.excisionMap (X := TopCat.of X) φ.source (φ.symm '' K)ᶜ
  apply (cancel_epi (TopPair.singularHomologyMap e intOp 25)).1
  have he (z : X) (hz : z ∉ (φ.symm '' K)ᶜ) :
      e ≫ pointInc _ z hz = cutToPoint (U := φ.source) z hz := by
    apply TopPair.hom_ext_of_fst
    rfl
  unfold hom25
  rw [← Category.assoc, ← Category.assoc, ← TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMap_comp, he, he]
  rw [restrict_center φ x hx Subset.rfl h₀, restrict_center φ y hy Subset.rfl h₁]
  let p : unitInterval → SignModel :=
    fun t => (1 - (t : ℝ)) • φ x + (t : ℝ) • φ y
  have cp : Continuous p := by unfold p; fun_prop
  have cf : Continuous (fun z : φ.source => φ z) :=
    continuousOn_iff_continuous_domRestrict.mp φ.continuousOn
  refine eval_homotopy (fun q => φ q.2 - p q.1)
    ((cf.comp continuous_snd).sub (cp.comp continuous_fst)) ?_ ?_ ?_
  · intro t z hz heq
    apply hz
    refine ⟨p t, hv ha hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _), ?_⟩
    rw [← sub_eq_zero.mp heq, φ.left_inv z.property]
  · intro z; simp [p]
  · intro z; simp [p]

private theorem eval_comp_eq {A B C D : (ModuleCat.{0} ℤ)ᵒᵖ}
    (i : A ⟶ B) (j : A ⟶ C) (u : B ⟶ D) (v : C ⟶ D)
    (w : D ⟶ intOp) (h : i ≫ u = j ≫ v) :
    i.unop ((u ≫ w).unop (1 : ℤ)) = j.unop ((v ≫ w).unop (1 : ℤ)) := by
  have hc := congrArg (fun m => (m ≫ w).unop) h
  exact ConcreteCategory.congr_hom hc (1 : ℤ)

theorem compact_extend (D : Set X) (φ : OpenPartialHomeomorph X SignModel)
    (K : Set SignModel) (hk : IsCompact K) (hv : Convex ℝ K) (ht : K ⊆ φ.target)
    (hd : ∀ z ∈ K, φ.symm z ∉ D)
    {x y : X} (hx : x ∈ φ.source) (hy : y ∈ φ.source) (ha : φ x ∈ K) (hb : φ y ∈ K)
    (h₀ : x ∉ D) (h₁ : y ∉ D) :
    extendAt D 25 x h₀ (signedPoint φ x hx) = extendAt D 25 y h₁ (signedPoint φ y hy) := by
  let i : ambient D ⟶ ambient (φ.symm '' K)ᶜ :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hw h => by
      obtain ⟨z,hz,he⟩ := h
      exact hd z hz (he.symm ▸ hw))
  have ax : x ∉ (φ.symm '' K)ᶜ := fun h => h ⟨_,ha,φ.left_inv hx⟩
  have ay : y ∉ (φ.symm '' K)ᶜ := fun h => h ⟨_,hb,φ.left_inv hy⟩
  have e : hom25 (pointInc _ x h₀) ≫ (centeredChart φ x hx).hom =
      hom25 (pointInc _ y h₁) ≫ (centeredChart φ y hy).hom := by
    have h := compact_compare φ K hk hv ht hx hy ha hb ax ay
    have e₁ : pointInc _ x h₀ = i ≫ pointInc _ x ax := by
      apply TopPair.hom_ext_of_fst
      rfl
    have e₂ : pointInc _ y h₁ = i ≫ pointInc _ y ay := by
      apply TopPair.hom_ext_of_fst
      rfl
    unfold hom25 at h ⊢
    rw [e₁, e₂, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
      Category.assoc, Category.assoc, h]
  exact eval_comp_eq (hom25 (pointInc _ x h₀)) (hom25 (pointInc _ y h₁))
    (centeredChart φ x hx).hom (centeredChart φ y hy).hom signOrigin.hom e

#print axioms compact_extend
end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481
