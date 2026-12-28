module
public import StructureCompetition.Angular.WeightedMenu

/-! Moving the original product polynomial into its actual finite-ℓᵖ metric
does not alter its core, and binary optimization gives its true menu optimum. -/
@[expose] public section
namespace StructureCompetition.Angular
open Filter Topology Set Real
open scoped ENNReal
noncomputable section
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

theorem homeo_target_stable (f : P → X) (e : X ≃ₜ Y) : stableCore (e ∘ f)=stableCore f := by
  have step : glaeserStepHom (e ∘ f)=glaeserStepHom f := by
    ext S x
    change (x ∈ glaeserStep (e ∘ f) S) ↔ _
    rw [mem_glaeserStep_iff]
    change _ ↔ x ∈ glaeserStep f S
    rw [mem_glaeserStep_iff]
    apply and_congr_right
    intro _
    have hnb (U : Set X) :
        e '' U ∈ 𝓝[e '' closure (range f)] (e (f x)) ↔ U ∈ 𝓝[closure (range f)] (f x) := by
      rw [←e.isEmbedding.map_nhdsWithin_eq,Filter.mem_map,e.injective.preimage_image]
    simp only [range_comp,←e.image_closure,Function.comp_apply,←image_image,hnb]
  rw [stableCore_eq_gfp,step,←stableCore_eq_gfp]

theorem lp_product_outputs {s : ℕ} (p : ℝ≥0∞) (f : P → ℂ) :
    ∃ e : (Fin s → ConnectedComponents (stableCore f)) ≃
      ConnectedComponents (stableCore (WithLp.toLp p ∘ factorProduct f s)),
      ∀ c, outSet (WithLp.toLp p ∘ factorProduct f s) (e c) =
        lpBox p (fun i => outSet f (c i)) := by
  let H := factorProduct f s
  let b := (PiLp.homeomorph p (fun _ : Fin s => ℂ)).symm
  have ch : stableCore (b ∘ H)=stableCore H := homeo_target_stable H b
  have hc := stable_components (b ∘ H)
  have hc' := (congrArg (fun A => @ComponentsOf _ (ConnectedComponents (stableCore (b ∘ H))) _ A (stableComponentSet (b ∘ H))) ch).mp hc
  obtain ⟨e,he⟩ := (stable_components H).matching hc'
  obtain ⟨d,hd⟩ := stable_component_product (fun _ : Fin s => f)
  refine ⟨d.trans e,fun c => ?_⟩
  change closure ((b ∘ H) '' stableComponentSet (b ∘ H) (e (d c))) = _
  rw [←he,Set.image_comp b H,←b.image_closure,show closure (H '' stableComponentSet H (d c)) = _ from (hd c).2]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact mem_univ_pi.mp hy
  · intro hx;exact ⟨b.symm x,mem_univ_pi.mpr hx,b.apply_symm_apply x⟩


/-- In the true Lp output metric, optimizing over *all* genuine stable
components gives exactly the optimization over the two long cones per block. -/
theorem BinaryOutputs.lp_optimization {s : ℕ} (hs : 0<s) {f : P → ℂ}
    (h : BinaryOutputs f) (p : ℝ≥0∞) [Fact (1≤p)] {j : ℕ} (hj : 1≤j) :
    W_M (WithLp.toLp p ∘ factorProduct f s)
        (Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1) j =
      W (h.wordBox p) (Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1) j := by
  classical
  let F : (Fin s → P) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ factorProduct f s
  let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
  let S := fun c => F '' stableComponentSet F c
  let A := fun τ : Fin s → Bool => h.wordBox p τ
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨e,he⟩ := lp_product_outputs (s:=s) p f
  let : Nonempty (ConnectedComponents (stableCore F)) := ⟨e (fun _ => h.component false)⟩
  have hk : IsCompact K := isCompact_sphere ..
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hne c : (S c).Nonempty := (stableComponentSet_nonempty F c).image _
  have bc (τ : Fin s → Bool) : closedAttainable A τ = A τ := by
    change closure (h.wordBox p τ) = h.wordBox p τ
    rw [show h.wordBox p τ= outSet F (e (fun i => h.component (τ i))) from (he _).symm]
    exact isClosed_closure.closure_eq
  have bn (τ : Fin s → Bool) : (A τ).Nonempty := by
    change (h.wordBox p τ).Nonempty
    rw [show h.wordBox p τ = outSet F (e (fun i => h.component (τ i))) from (he _).symm]
    exact (hne _).closure
  change W S K j = W A K j
  refine (W_eq_of_mutual_domination S A hk hn hne bn ?_ ?_).1 j hj
  · intro c
    choose τ hτ using fun i => h.dominates ((e.symm c) i)
    refine ⟨τ, ?_⟩
    rw [bc]
    change outSet F c ⊆ lpBox p _
    have ec := he (e.symm c)
    rw [e.apply_symm_apply] at ec
    rw [show outSet F c = _ from ec]
    exact fun _ hu i => hτ i (hu i)
  · intro τ
    refine ⟨e (fun i => h.component (τ i)), ?_⟩
    rw [bc]
    change h.wordBox p τ ⊆ outSet F _
    exact le_of_eq (he _).symm

#print axioms BinaryOutputs.lp_optimization


/-- The same optimized binary error is the minimum over arbitrary continuous
surjective presentations: both robust and stable menus are attained on
the canonical single presentation, simultaneously at every budget. -/
theorem BinaryOutputs.lp_presentation_minimum {s : ℕ} (hs : 0<s) {f : P → ℂ}
    (h : BinaryOutputs f) (p : ℝ≥0∞) [Fact (1≤p)] :
    let F : (Fin s → P) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ factorProduct f s
    let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
    let A := h.wordBox (s:=s) p
    (∀ (Q : Type _) [TopologicalSpace Q] (q : Q → Fin s → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (F ∘ q)))], ∀ j≥1,
        W A K j ≤ W_R (F ∘ q) K j) ∧
    (∀ (Q : Type _) [TopologicalSpace Q] (q : Q → Fin s → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (stableCore (F ∘ q)))], ∀ j≥1,
        W A K j ≤ W_M (F ∘ q) K j) ∧
    (Continuous (universalProj F) ∧ Function.Surjective (universalProj F) ∧
      ∀ j≥1, W_R (F ∘ universalProj F) K j = W A K j ∧
        W_M (F ∘ universalProj F) K j = W A K j) := by
  classical
  dsimp only
  let F : (Fin s → P) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ factorProduct f s
  let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨e,_⟩ := lp_product_outputs (s:=s) p f
  let : Nonempty (ConnectedComponents (stableCore F)) := ⟨e (fun _ => h.component false)⟩
  have hk : IsCompact K := isCompact_sphere ..
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have H := theorem1_simultaneous_minimum F
  refine ⟨?_,?_,H.2.2.1,H.2.2.2.1,?_⟩
  · intro Q inst q hc hq Hn j hj
    exact (h.lp_optimization hs p hj).ge.trans (W_M_le_W_R_comp F hc hq hk hn hj)
  · intro Q inst q hc hq Hn j hj
    exact (h.lp_optimization hs p hj).ge.trans (W_M_le_W_M_comp F hc hq hk hn hj)
  · intro j hj
    have u := H.2.2.2.2.2.2 hk hn
    exact ⟨(u.1 j hj).trans (h.lp_optimization hs p hj),
      (u.2.1 j hj).trans (h.lp_optimization hs p hj)⟩

#print axioms BinaryOutputs.lp_presentation_minimum

#print axioms homeo_target_stable
#print axioms lp_product_outputs
end
end StructureCompetition.Angular
