# 第七章外部重述

四段源码各自作为独立 Lean 文件运行。第一段检查三条内在定理与稳定极小值，第二段检查最少覆盖基数，第三段检查原坐标实现与同时极小，第四段检查任意闭目标。

## CheckBase.lean

```lean
import StructureCompetition.Intrinsic.OpenPresentation
import StructureCompetition.SemiGeometry.Minima

open StructureCompetition StructureCompetition.Intrinsic
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open Set Topology

variable {P Q E Y : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {e : P → E} {f : P → Y}

example [Nonempty P] (he : IsEmbedding e) (hf : Continuous f)
    (hg : Semi (fun z => z ∈ Diagram e f)) {K : Set Y} (hk : IsCompact K) (hn : K.Nonempty)
    {ι : Type} [Nonempty ι] (A : ι → Set P) (ne : ∀ i, (A i).Nonempty)
    (inside : ∀ i, ∃ c, A i ⊆ closure (componentSet f c)) :
    Finite (ConnectedComponents (robustLocus f)) ∧
    (∀ c, IsOpen (componentSet f c) ∧ IsPathConnected (componentSet f c)) ∧
    (⋃ c, closure (f '' componentSet f c)) = closure (range f) ∧
    (∀ j ≥ 1, W_R f K j ≤ W (fun i => f '' A i) K j) ∧
    (closure (⋃ i, f '' A i) = closure (range f) → ∀ j ≥ 1,
      W_R f K j - W_inf_R f K ≤ W (fun i => f '' A i) K j - W_inf (fun i => f '' A i) K) := by
  have h := maximal_strategies he hf hg hk hn A ne inside
  exact ⟨robust_finite he hg, robust_component he hg, closed_cover he hf hg,
    h.1, fun dense => (h.2 dense).2⟩

example [Nonempty P] (he : IsEmbedding e) (hf : Continuous f)
    (hg : Semi (fun z => z ∈ Diagram e f)) {q : Q → P} (hq : Presents e q)
    (ho : IsOpenMap q) {K : Set Y} (hk : IsCompact K) (hn : K.Nonempty) :
    openLocus (f ∘ q) = q ⁻¹' openLocus f ∧
    robustLocus (f ∘ q) = q ⁻¹' robustLocus f ∧
    (∀ i, glaeserIter (f ∘ q) i = q ⁻¹' glaeserIter f i) ∧
    (∀ j ≥ 1, W_R f K j ≤ W_R (f ∘ q) K j) ∧ W_inf_R (f ∘ q) K = W_inf_R f K ∧
    ((∀ p, IsConnected (q ⁻¹' {p})) ∨ IsProperMap q ∨ IsCoveringMap q →
      range (fun a => closure ((f ∘ q) '' componentSet (f ∘ q) a)) =
        range (fun b => closure (f '' componentSet f b)) ∧
      ∀ j ≥ 1, W_R (f ∘ q) K j = W_R f K j) := by
  obtain ⟨o,r,i,_,m⟩ := Presentations.open_presentation he hg hf hq ho
  obtain ⟨le,eq,same,_⟩ := m K hk hn
  exact ⟨o,r,i,le,eq,same⟩

example [Nontrivial Y] {ι : Type} [Finite ι] [Nonempty ι] (S : ι → Set Y)
    (closed : ∀ i, IsClosed (S i)) (zero : ∀ i, 0 ∈ S i)
    (cone : ∀ i (t : ℝ), 0 ≤ t → ∀ y ∈ S i, t • y ∈ S i) {j : ℕ} (hj : 1 ≤ j) :
    (∀ N : RealNorm Y, WithNorm.W_inf_norm N S < WithNorm.W_norm N S j) ↔
    (⋃ i, S i) = univ ∧ ∀ T : Finset ι, T.Nonempty → T.card ≤ j → (⋃ i ∈ T, S i) ≠ univ :=
  theorem3_norm_robust_strict_advantage S closed zero cone hj

example [Nonempty P] (he : IsEmbedding e) (hf : Continuous f)
    (hg : Semi (fun z => z ∈ Diagram e f)) :
    stableCore f = glaeserIter f (dimension (closure (range f))) ∧
    (∀ (D : Type) [TopologicalSpace D] (q : D → P), Presents e q →
      ∀ K : Set Y, W_inf_R (f ∘ q) K = W_inf_target f K ∧ W_inf_M (f ∘ q) K = W_inf_target f K) ∧
    ∀ K : Set Y, IsCompact K → K.Nonempty → ∀ j ≥ 1,
      IsLeast (robustCosts e f K j) (W_M f K j) ∧ IsLeast (stableCosts e f K j) (W_M f K j) ∧
      ((∀ (D : Type) [TopologicalSpace D] (q : D → P), Presents e q →
        W_inf_R (f ∘ q) K < W_R (f ∘ q) K j) ↔ W_inf_target f K < W_M f K j) := by
  refine ⟨(stabilization he hg).2,fun _ _ _ hq => presentation_adaptive he hg hf hq,?_⟩
  intro K hk hn j hj
  have m := least_errors he hf hg hk hn hj
  exact ⟨m.1,m.2,strict_iff he hf hg hk hn hj⟩
```

## CheckSharp.lean

```lean
import StructureCompetition.Intrinsic.SharpProjection
import StructureCompetition.SemiGeometry.StableSets

open StructureCompetition StructureCompetition.Intrinsic
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open Set Topology

def ExactCount {Y ι : Type} [MetricSpace Y] (S : ι → Set Y) (K : Set Y) (r : ℕ) :=
  IsLeast {k | ∃ T : Finset ι, T.Nonempty ∧ T.card = k ∧ K ⊆ ⋃ i ∈ T, closure (S i)} r

lemma exact_of_error {Y ι : Type} [MetricSpace Y] [Finite ι] [Nonempty ι]
    {S : ι → Set Y} {K : Set Y} {r : ℕ} (hs : ∀ i, (S i).Nonempty)
    (hk : IsCompact K) (hn : K.Nonempty) (hr : 1 ≤ r)
    (small : ∀ j ≥ 1, j < r → 0 < W S K j) (zero : W S K r = 0) :
    ExactCount S K r := by
  have bound (T : Finset ι) (ht : T.Nonempty) (hc : K ⊆ ⋃ i ∈ T, closure (S i)) : r ≤ T.card := by
    have pos := Finset.card_pos.mpr ht
    by_contra! bad
    apply (small T.card pos bad).not_ge
    refine (W_le_iff_closed_nbhd_cover S hk hn pos 0).mpr ⟨T,ht,le_rfl,?_⟩
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion₂.mpr ⟨i,hi,(Metric.infDist_zero_of_mem h).le⟩
  obtain ⟨T,ht,hcard,hc⟩ := (W_le_iff_closed_nbhd_cover S hk hn hr 0).mp zero.le
  have cover : K ⊆ ⋃ i ∈ T, closure (S i) := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion₂.mpr ⟨i,hi,(isClosed_closure.mem_iff_infDist_zero (hs i).closure).mpr
      (le_antisymm h Metric.infDist_nonneg)⟩
  refine ⟨⟨T,ht,le_antisymm hcard (bound T ht cover),cover⟩,?_⟩
  rintro _ ⟨U,hu,rfl,cov⟩
  exact bound U hu cov

example (d r : ℕ) (valid : d = 1 ∧ r = 2 ∨ 2 ≤ d ∧ 2 ≤ r) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (s : Set E) (π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
      let f : s → V d := fun x => π x.val
      let K := Metric.sphere (0 : V d) 1
      Semi (fun x => x ∈ s) ∧ IsClosed s ∧ IsConnected s ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ j < d, ∃ c : ConnectedComponents (glaeserIter f j),
        K ⊆ closure (f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})))) ∧
      ExactCount (fun c : ConnectedComponents (glaeserIter f d) =>
        f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K r ∧
      ExactCount (fun c => f '' stableComponentSet f c) K r ∧
      ExactCount (fun c => f '' componentSet f c) K r := by
  obtain ⟨E,g,v,n,s,π,hs,hg,hc⟩ := sharp_projection d r valid
  let f : s → V d := fun x => π x.val
  let K := Metric.sphere (0 : V d) 1
  obtain ⟨closed,conn,prop,onto,before,small,h1,h2,h3⟩ := hc
  refine ⟨E,g,v,n,s,π,hs,closed,conn,prop,onto,before,?_⟩
  have hd : 0 < d := by omega
  have hr : 1 ≤ r := by omega
  let : NeZero d := ⟨hd.ne'⟩
  let : Nonempty s := conn.nonempty.to_subtype
  have he : IsEmbedding (Subtype.val : s → E) := IsEmbedding.subtypeVal
  have hf : Continuous f := prop.continuous
  let := robust_finite he hg
  let := stable_finite he hg
  let := robust_nonempty he hf hg
  let := stable_nonempty he hf hg
  have hk : IsCompact K := isCompact_sphere 0 1
  have hn : K.Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V d)
    exact ⟨‖x‖⁻¹ • x,by simp [K,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  refine ⟨?_,exact_of_error (fun i => (stableComponentSet_nonempty f i).image f) hk hn hr
    (fun j hj lt => (small j hj lt).2.1) h2,
    exact_of_error (fun i => (componentSet_nonempty f i).image f) hk hn hr
    (fun j hj lt => (small j hj lt).2.2) h3⟩
  let a : glaeserIter f d → E := fun z => z.val.val
  have ha : IsEmbedding a := he.comp IsEmbedding.subtypeVal
  have hdg := semi_iter he hg d
  rw [image_eq_range] at hdg
  let := finite_embedded ha hdg
  have existsC : Nonempty (ConnectedComponents (glaeserIter f d)) := by
    obtain ⟨c⟩ := stable_nonempty he hf hg
    obtain ⟨x,hx⟩ := stableComponentSet_nonempty f c
    exact ⟨ConnectedComponents.mk ⟨x,stableCore_subset_glaeserIter f d
      (stableComponentSet_subset_stableCore f c hx)⟩⟩
  refine exact_of_error ?_ hk hn hr (fun j hj lt => (small j hj lt).1) h1
  intro i
  obtain ⟨u,hu⟩ := ConnectedComponents.surjective_coe i
  exact ⟨f u.val,⟨u.val,⟨u,hu,rfl⟩,rfl⟩⟩
```

## CheckProper.lean

```lean
import StructureCompetition.Triangulation.ProperRealization
open StructureCompetition StructureCompetition.Intrinsic StructureCompetition.Intrinsic.Geometric
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open Set Topology

variable {P E Y : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {e : P → E} {f : P → Y} {M : Set P} {L : Set Y}

example (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f))
    (hm : Semi (fun x => x ∈ e '' M)) (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hf : Continuous f) (into : ∀ p, f p ∈ L)
    (ho : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧ ∀ k ≥ N,
      let q := c.project k
      let Z := c.positive k
      IsClosed (c.space k) ∧
      Semi (fun z : E × ℝ => z ∈ range (fun u : c.space k => (e (q u),c.height k u))) ∧
      IsProperMap q ∧ Continuous (c.base k) ∧ q ∘ c.base k = id ∧
      (∀ x, ∃ b ∈ Icc (0:ℝ) 1, c.height k '' (q ⁻¹' {x}) = Icc 0 b) ∧
      IsOpen Z ∧ q '' Z = M ∧
      (∀ z ∈ Z, ∀ U ∈ 𝓝 z, (f ∘ q) '' (U ∩ Z) ∈ 𝓝[L] (f (q z))) ∧
      (∃ p : Z → M, (∀ z, (p z).val = q z.val) ∧
        ∃ g : M → Z, Trace (downstairs e M) (upstairs e c k Z) g ∧
          Motion (upstairs e c k Z) (upstairs e c k Z) id (g ∘ p) ∧
          Motion (downstairs e M) (downstairs e M) id (p ∘ g)) := by
  obtain ⟨ι,fin,c,N,hN,h⟩ := Triangulation.proper_realization he hg hm ht hL
    hf.continuousOn (fun x _ => into x) ho
  refine ⟨ι,fin,c,N,hN,?_⟩
  intro k hk q Z
  obtain ⟨a,w,_,g,t,m,n⟩ := h k hk
  refine ⟨a.closed,?_,a.proper,a.section_continuous,a.section_id,a.intervals,a.positive,
    a.image,a.open_output,w.project,fun _ => rfl,g,t,m,n⟩
  have hs : Semi (fun z : E × ℝ => z.1 ∈ range e ∧ z.2 = 0) :=
    ((semi_parameter hg).preimage PMap.fst).and PMap.snd.scalar.zero
  apply (hs.or w.upper).congr
  rintro ⟨x,s⟩
  constructor
  · rintro (⟨⟨p,rfl⟩,hs⟩|⟨z,hz⟩)
    · exact ⟨c.base k p,Prod.ext rfl hs.symm⟩
    exact ⟨z.val,hz⟩
  rintro ⟨z,eq⟩
  rcases c.zero_or_positive k z with b | pos
  · left
    refine ⟨⟨q z,congrArg Prod.fst eq⟩,?_⟩
    exact (congrArg Prod.snd eq).symm.trans (congrArg (c.height k) b)
  exact Or.inr ⟨⟨z,pos⟩,eq⟩

example (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f)) (hf : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧ ∀ k ≥ N,
      let q := c.project k
      let A := robustLocus (f ∘ q)
      let B := stableCore (f ∘ q)
      IsProperMap q ∧ Presents e q ∧
      A = c.positive k ∪ c.base k '' robustLocus f ∧ B = q ⁻¹' stableCore f ∧
      (∃ b : ConnectedComponents A ≃ ConnectedComponents (stableCore f),
        ∀ i, (f ∘ q) '' Contact.part A i = f '' stableComponentSet f (b i)) ∧
      EquivOver e c k (stableCore f) ∅ (c.positive k) ∧
      EquivOver e c k (stableCore f) (robustLocus f) A ∧
      EquivOver e c k (stableCore f) (stableCore f) B ∧
      (∀ K : Set Y, IsCompact K → K.Nonempty → ∀ j ≥ 1,
        W_R (f ∘ q) K j = W_M f K j ∧ W_M (f ∘ q) K j = W_M f K j ∧
        IsLeast (robustCosts e f K j) (W_M f K j) ∧ IsLeast (stableCosts e f K j) (W_M f K j)) ∧
      (∀ D : RealNorm Y, ∀ K : Set (WithNorm D), ∀ j : ℕ,
        let g := WithNorm.ofX D ∘ f
        W (fun i => (g ∘ q) '' componentSet (f ∘ q) i) K j =
          W (fun i => g '' stableComponentSet f i) K j ∧
        W (fun i => (g ∘ q) '' stableComponentSet (f ∘ q) i) K j =
          W (fun i => g '' stableComponentSet f i) K j) := by
  obtain ⟨ι,fin,c,N,hN,h⟩ := Triangulation.proper_minimum_and_homotopies he hg hf
  refine ⟨ι,fin,c,N,hN,?_⟩
  intro k hk q A B
  have m := h k hk
  have a := m.minimum
  obtain ⟨b,hb⟩ := a.robust_parts
  refine ⟨a.model.proper,a.model.presentation,a.robust,a.core,⟨b,?_⟩,
    m.positive,m.robust,m.stable,?_,fun D K j => (Contact.all_norms a D K).1 j⟩
  · intro i
    rw [image_comp]
    exact congrArg (Set.image f) (hb i)
  intro K hk hn j hj
  have r := (a.all_menus K).1 j
  have s := (a.all_menus K).2.1 j
  have least := m.least K hk hn j hj
  exact ⟨r,s,r ▸ least.1,s ▸ least.2.1⟩
```

## CheckTarget.lean

```lean
import StructureCompetition.Triangulation.FixedTarget
open StructureCompetition StructureCompetition.Intrinsic StructureCompetition.Intrinsic.Relative
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open Set Topology

variable {P E Y : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {e : P → E} {f : P → Y} {L : Set Y}

example (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : Continuous f) (into : ∀ p, f p ∈ L) :
    ∃ (M : Set P) (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ),
      Largest f L M ∧ Semi (fun x => x ∈ e '' M) ∧ 0 < N ∧ ∀ k ≥ N,
      let q := c.project k
      let R := interior {x | ∀ U ∈ 𝓝 x, (f ∘ q) '' U ∈ 𝓝[L] (f (q x))}
      IsProperMap q ∧ Largest (f ∘ q) L (q ⁻¹' M) ∧
      R = c.positive k ∪ c.base k '' Robust f L ∧ q '' R = M ∧
      (∃ b : ConnectedComponents R ≃ ConnectedComponents M, ∀ i,
        q '' Contact.part R i = Contact.part M (b i) ∧
        (f ∘ q) '' Contact.part R i = f '' Contact.part M (b i)) ∧
      EquivOver e c k M ∅ (c.positive k) ∧ EquivOver e c k M (Robust f L) R ∧
      EquivOver e c k M M (q ⁻¹' M) := by
  have maps : MapsTo f univ L := fun p _ => into p
  obtain ⟨M,h,hm,ι,fin,c,N,hN,w⟩ := Triangulation.proper_fixed_target he hg hf ht hL maps
  refine ⟨M,ι,fin,c,N,h,hm,hN,?_⟩
  intro k hk q R
  have t := w k hk
  have u := t.model
  exact ⟨u.realizes.proper,u.lifted,u.locus,u.robust_image,u.robust_parts,
    t.positive,t.robust,t.largest⟩
```
