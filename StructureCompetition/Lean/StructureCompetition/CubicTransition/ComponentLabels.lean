module

public import StructureCompetition.CubicTransition.Assignments
public import StructureCompetition.CubicTransition.CriticalMatrix

/-! Counts for actual components of arbitrary continuous presentations. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

open MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {t a b : ℝ} {I : Type*}
variable {Q : Type*} [TopologicalSpace Q]


/-- The labels need not be unique or distinct. Each chosen cut must
contain the entire output for that component, independently of the target. -/
def Labelled (ht : 1 ≤ t) (b : ℝ) (A : I → Set (Schatten 𝕜 n ht))
    (f : I → Fin (n+1)) : Prop :=
  ∀ i, (A i).Nonempty ∧ A i ⊆ normCut ht b (f i)

theorem native_stable_label (ht : 1 ≤ t) (ha : 0 < a) :
    ∀ c, ∃ p : Fin (n+1), cubic (𝕜 := 𝕜) ht a '' stableComponentSet (cubic ht a) c ⊆
      normCut ht (2*a^3) p := by
  unfold stableComponentSet
  rw [cubic_loci]
  intro c
  let e := schattenEquiv 𝕜 n ht
  let g := matPoly (𝕜 := 𝕜) (n := n) (cubicPoly a)
  have h : cubic ht a '' componentSet (cubic ht a) c ∈
      Set.range (fun d => e '' (g '' componentSet g d)) := by
    rw [← RankOneAtom.component_images_post_homeomorph]
    exact Set.mem_range_self c
  obtain ⟨d,he⟩ := h
  obtain ⟨p,hp⟩ := cut_of_component ha d
  refine ⟨p,(Set.image_mono ?_).trans
    (he.symm.subset.trans (Set.image_mono (subset_closure.trans hp)))⟩
  rintro _ ⟨⟨y,hy⟩,hy',rfl⟩
  exact ⟨hy,hy'⟩

/-- A continuous surjection suffices. Neither openness of the
presentation nor finiteness of its component space is assumed. -/
theorem component_labels (ht : 1 ≤ t) (ha : 0 < a) {q : Q → HermitianMat 𝕜 n}
    (hq : Continuous q) (hs : Function.Surjective q) :
    (∃ f, Labelled ht (2*a^3)
      (fun i => (cubic ht a ∘ q) '' componentSet (cubic ht a ∘ q) i) f) ∧
    ∃ f, Labelled ht (2*a^3)
      (fun i => (cubic ht a ∘ q) '' stableComponentSet (cubic ht a ∘ q) i) f := by
  let g := cubic (𝕜 := 𝕜) (n := n) ht a
  choose p hp using (native_stable_label (𝕜 := 𝕜) (n := n) ht ha)
  constructor
  · choose d hd using fun i => (robustComponent_maps_into_stableCore g hq hs i).exists
    refine ⟨p ∘ d, fun i => ⟨(componentSet_nonempty _ i).image _,?_⟩⟩
    dsimp only [Function.comp_apply]
    rw [Set.image_comp]
    exact (Set.image_mono (hd i)).trans (hp _)
  · choose d hd using fun i => (stableComponent_maps_into g hq hs i).exists
    refine ⟨p ∘ d, fun i => ⟨(stableComponentSet_nonempty _ i).image _,?_⟩⟩
    dsimp only [Function.comp_apply]
    rw [Set.image_comp]
    exact (Set.image_mono (hd i)).trans (hp _)

theorem Labelled.menu_le {ht : 1 ≤ t} {A : I → Set (Schatten 𝕜 n ht)} {f : I → Fin (n+1)}
    (h : Labelled ht b A f) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    (T : Finset I) (hT : T.Nonempty) :
    menuErr (normCut ht b) K (T.image f) (hT.image f) ≤ menuErr A K T hT := by
  rw [menuErr_le_iff _ hne _ _ _ hK]
  intro x hx
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hT (fun i => strategyErr A i x)
  have h₁ : menuPointErr (normCut ht b) (T.image f) (hT.image f) x ≤
      strategyErr (normCut ht b) (f i) x :=
    Finset.inf'_le (f := fun j => strategyErr (normCut ht b) j x) (Finset.mem_image_of_mem f hi)
  have h₂ : strategyErr (normCut ht b) (f i) x ≤ strategyErr A i x :=
    Metric.infDist_le_infDist_of_subset (closure_mono (h i).2) ((h i).1.mono subset_closure)
  exact (h₁.trans h₂).trans (he.symm.trans_le (menuPointErr_le_menuErr A hK T hT hx))

variable {d k : ℕ → ℕ} {height scale : ℕ → ℝ} {c : ℝ} {F : ℝ → ℝ}

open Classical in
/-- Give the initial empty menus a total value, used only before
the eventually nonempty part of a sequence. -/
noncomputable def componentError {X : Type*} [PseudoMetricSpace X]
    (A : I → Set X) (K : Set X) (T : Finset I) : ℝ :=
  if h : T.Nonempty then menuErr A K T h else 0

/-- Every asymptotically optimal original or upstairs menu exhausts
the budget even after merging equal counts. The same distribution
results if every assigned count is retained with its multiplicity. -/
def ComponentLimit (𝕜 : Type*) [RCLike 𝕜] (d k : ℕ → ℕ) (height scale : ℕ → ℝ)
    (ht : 1 ≤ t) (c : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (J : ℕ → Type*)
    (A : (N : ℕ) → J N → Set (Schatten 𝕜 (d N) ht))
    (K : (N : ℕ) → Set (Schatten 𝕜 (d N) ht))
    (T : (N : ℕ) → Finset (J N)) (f : (N : ℕ) → J N → Fin (d N+1)),
    (∀ᶠ N in atTop, IsCompact (K N) ∧ Metric.sphere 0 1 ⊆ K N ∧
      K N ⊆ Metric.closedBall 0 1) →
    (∀ᶠ N in atTop, Labelled ht (height N) (A N) (f N)) →
    (∀ᶠ N in atTop, (T N).Nonempty ∧ (T N).card ≤ k N) →
    Tendsto (fun N => scale N * (componentError (A N) (K N) (T N)) ^ t) atTop (𝓝 c) →
    Tendsto (fun N => (((T N).image (f N)).card:ℝ)/k N) atTop (𝓝 1) ∧
    TendstoUniformly (fun N => cutCDF ((T N).image (f N))) F atTop ∧
    Tendsto (fun N => ((T N).card:ℝ)/k N) atTop (𝓝 1) ∧
    TendstoUniformly (fun N => assignedCDF (T N) (f N)) F atTop

theorem component_limit (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hb : ∀ᶠ N in atTop, 0 ≤ height N) (hs : ∀ᶠ N in atTop, 0 ≤ scale N)
    (ho : Tendsto (edgeProblem d k height scale t).optimum atTop (𝓝 c))
    (hl : CutLimit d k height scale t c F) :
    ComponentLimit 𝕜 d k height scale ht c F := by
  intro J A K T f hK hf hT hv
  let U := fun N => (T N).image (f N)
  have hu : ∀ᶠ N in atTop, (U N).Nonempty ∧ (U N).card ≤ k N :=
    hT.mono fun N h => ⟨h.1.image _,Finset.card_image_le.trans h.2⟩
  have hv' : Tendsto (fun N => scale N * (menuValue (height N) t (U N)) ^ t)
      atTop (𝓝 c) := by
    refine ho.squeeze' hv ?_ ?_
    · filter_upwards [hd,hb,hs,hu] with N hn hb' hs' h
      let R := CutPath.ofMenu (U N) h.1
      have hm := gridMenu_valid (height := height) (scale := scale) (t := t) (k := k)
        (P := R) hn h.2
      have he := value_eq (k := k) ht hb' hs' hn (gridMenu_tracks hn R)
      rw [show R.menu = U N from CutPath.ofMenu_menu _ _] at he
      exact ((edgeProblem d k height scale t).optimum_le _ _ hm).trans_eq he
    · filter_upwards [hd,hb,hs,hK,hf,hT] with N hn hb' hs' hK' hf' hT'
      rw [componentError,dite_eq_left hT'.1]
      apply mul_le_mul_of_nonneg_left _ hs'
      apply Real.rpow_le_rpow (cut_value_nonneg ht hb' hn (hT'.1.image _)) _ (by linarith)
      rw [menuValue_eq ht hb' hn (hT'.1.image (f N)) hK'.1 hK'.2.1 hK'.2.2]
      exact hf'.menu_le hK'.1 (test_nonempty ht hn hK'.2.1) _ _
  obtain ⟨hr,hf'⟩ := hl U hu hv'
  exact ⟨hr,hf',assigned_limit hk T f hT hr hf'⟩

theorem fixed_component_limit (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t)
    {ζ : ℝ} (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    ComponentLimit 𝕜 d k (fun N => fixedHeight t ζ (d N)) (fun N => (k N:ℝ))
      ht (fixedJ t ζ) (fun x => (∫ u in (0:ℝ)..min 1 (max 0 x), fixedH t ζ u) / fixedJ t ζ) := by
  obtain ⟨ho,hl⟩ := fixed_edge_spacing ht hζ hd hk hkd
  have hb : ∀ᶠ N in atTop, 0 ≤ fixedHeight t ζ (d N) :=
    Eventually.of_forall fun _ => fixedHeight_nonneg _ hζ.1 _
  have hs : ∀ᶠ N in atTop, 0 ≤ (k N:ℝ) := Eventually.of_forall fun _ => Nat.cast_nonneg _
  exact component_limit 𝕜 ht hd hk hb hs ho (transfer_cuts ht hd hb hs hl)

theorem critical_component_limit (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t)
    {α : ℝ} (hα : α < 1/t) (hc : IsLevel 0 (criticalG t α) c)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    ComponentLimit 𝕜 d k (fun N => criticalHeight t α (d N) (k N))
      (fun N => (k N:ℝ)^(t+1)) ht c (distribution (criticalG t α c)) := by
  obtain ⟨c',_,hu,ho,hl⟩ := critical_edge_spacing ht hα hd hk hkd
  rw [hu c hc]
  exact component_limit 𝕜 ht hd hk ((critical_height_pos t α hd hk).mono fun _ h => h.le)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ho hl

end StructureCompetition.CubicTransition
