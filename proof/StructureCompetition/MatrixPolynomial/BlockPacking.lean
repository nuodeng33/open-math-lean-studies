module

public import StructureCompetition.MatrixPolynomial.BlockTopology

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


/-- An explicit witness family at tolerance δ. Each hypothesis has a
separate role: no strategy covers two witnesses, a strategy is assigned
to each witness, the assignment covers the ball, and boundary targets
can be covered by labels indexed by boundary witnesses. -/
structure BlockWitness {X : Type*} [PseudoMetricSpace X] [Zero X] {C : Type*}
    (S : C → Set X) (R δ : ℝ) (I : Type*) (edge : I → Prop) where
  point : I → X
  label : I → C
  inside : ∀ w, point w ∈ Metric.closedBall 0 R
  boundary : ∀ w, edge w → point w ∈ Metric.sphere 0 R
  separate : ∀ c v w, strategyErr S c (point v) ≤ δ → strategyErr S c (point w) ≤ δ → v = w
  cover : ∀ x ∈ Metric.closedBall 0 R, ∃ w, strategyErr S (label w) x ≤ δ ∧
    (x ∈ Metric.sphere 0 R → edge w)

/-- Matching separated witnesses and a cover give the exact threshold
for all positive menu sizes, without optimizing over permutations. -/
theorem W_le_iff_witnesses {X C I : Type*} [PseudoMetricSpace X]
    [Finite C] [Nonempty C] [Finite I] (S : C → Set X) {K : Set X}
    (hk : IsCompact K) (hne : K.Nonempty) (δ : ℝ) (point : I → X) (label : I → C)
    (hin : ∀ w, point w ∈ K)
    (hsep : ∀ c v w, strategyErr S c (point v) ≤ δ → strategyErr S c (point w) ≤ δ → v = w)
    (hcover : ∀ x ∈ K, ∃ w, strategyErr S (label w) x ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) :
    W S K j ≤ δ ↔ Nat.card I ≤ j := by
  classical
  rw [W_le_iff_closed_nbhd_cover S hk hne hj]
  constructor
  · rintro ⟨T,-,ht,hcov⟩
    have hx (w : I) : ∃ c ∈ T, strategyErr S c (point w) ≤ δ := by
      obtain ⟨c,hc,he⟩ := Set.mem_iUnion₂.mp (hcov (hin w))
      exact ⟨c,hc,he⟩
    choose c hc he using hx
    have hinj : Function.Injective (fun w => (⟨c w,hc w⟩ : T)) := by
      intro v w h
      have hcw : c v = c w := congrArg Subtype.val h
      exact hsep (c v) v w (he v) (hcw.symm ▸ he w)
    have hcard := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe] at hcard
    exact hcard.trans ht
  · intro h
    let inst := Fintype.ofFinite I
    let T := Finset.univ.image label
    obtain ⟨x,hx⟩ := hne
    obtain ⟨w,-⟩ := hcover x hx
    refine ⟨T, ⟨label w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
    · intro x hx
      obtain ⟨v,hv⟩ := hcover x hx
      exact Set.mem_iUnion₂.mpr ⟨label v,Finset.mem_image_of_mem _ (Finset.mem_univ v),hv⟩

/-- Strategy errors in the maximum metric have a coordinatewise
threshold test. Infima are over nonempty sets in each coordinate. -/
theorem pi_error_le_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (B : ∀ i, Set (X i))
    (hb : ∀ i, (B i).Nonempty) (x : ∀ i, X i) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.infDist x (Set.univ.pi B) ≤ δ ↔
      ∀ i, Metric.infDist (x i) (B i) ≤ δ := by
  have hne := Set.univ_pi_nonempty_iff.mpr hb
  constructor
  · intro h i
    refine le_trans ((Metric.le_infDist hne).mpr ?_) h
    intro y hy
    exact (Metric.infDist_le_dist_of_mem (hy i trivial)).trans (dist_le_pi_dist x y i)
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    have he (i : ι) : ∃ y ∈ B i, dist (x i) y < r :=
      (Metric.infDist_lt_iff (hb i)).mp ((h i).trans_lt hr)
    choose y hy hdist using he
    exact (Metric.infDist_le_dist_of_mem (Set.mem_univ_pi.mpr hy)).trans
      ((dist_pi_lt_iff (hδ.trans_lt hr)).mpr hdist).le

variable {ι : Type*} [Fintype ι]
variable {𝕜 : Type*} [RCLike 𝕜] {d : ι → ℕ} {P : ι → OddPosLeadPoly}

theorem block_error_classification (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ)
    (P : ι → OddPosLeadPoly) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ e : BlockLabels 𝕜 d P ≃ ConnectedComponents (robustLocus (blockMap 𝕜 d P)),
      ∀ a x, strategyErr (blockOutputs 𝕜 d P) (e a) x ≤ δ ↔
        ∀ i, strategyErr (compOutputs (P i)) (a i) (x i) ≤ δ := by
  obtain ⟨e,he⟩ := block_component_classification 𝕜 d P
  refine ⟨e,fun a x => ?_⟩
  have hn (i : ι) : (closedAttainable (compOutputs (P i)) (a i)).Nonempty :=
    ((componentSet_nonempty _ (a i)).image _).mono subset_closure
  unfold strategyErr
  rw [(he a).2.2]
  exact pi_error_le_iff _ hn x hδ

theorem pi_witness {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    {I : ι → Type*} {edge : ∀ i, I i → Prop}
    (b : ∀ i, BlockWitness (compOutputs (𝕜 := 𝕜) (n := d i) (P i)) R δ (I i) (edge i)) :
    Nonempty (BlockWitness (blockOutputs 𝕜 d P) R δ ((i : ι) → I i)
      (fun w => ∃ i, edge i (w i))) := by
  obtain ⟨e,he⟩ := block_error_classification 𝕜 d P hδ
  let p := fun (w : ∀ i, I i) (i : ι) => (b i).point (w i)
  let l := fun (w : ∀ i, I i) => e (fun i => (b i).label (w i))
  have hi (w) : p w ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall.mpr ((dist_pi_le_iff hR.le).mpr fun i =>
      Metric.mem_closedBall.mp ((b i).inside (w i)))
  refine ⟨⟨p,l,hi,?_,?_,?_⟩⟩
  · rintro w ⟨i,hwi⟩
    apply Metric.mem_sphere.mpr
    refine le_antisymm (Metric.mem_closedBall.mp (hi w)) ?_
    exact (Metric.mem_sphere.mp ((b i).boundary _ hwi)).symm.trans_le (dist_le_pi_dist (p w) 0 i)
  · intro c v w hv hw
    obtain ⟨a,rfl⟩ := e.surjective c
    exact funext fun i => (b i).separate (a i) _ _ ((he _ _).mp hv i) ((he _ _).mp hw i)
  · intro x hx
    have hxi := (dist_pi_le_iff hR.le).mp (Metric.mem_closedBall.mp hx)
    choose w hw hb using fun i => (b i).cover (x i) (Metric.mem_closedBall.mpr (hxi i))
    refine ⟨w,(he _ _).mpr hw,fun hs => ?_⟩
    by_contra! h
    have ht : dist x 0 < R := (dist_pi_lt_iff hR).mpr fun i =>
      lt_of_le_of_ne (hxi i) fun hi => h i (hb i (Metric.mem_sphere.mpr hi))
    exact ht.ne (Metric.mem_sphere.mp hs)

theorem card_bdry {I : Type*} [Finite I] (edge : I → Prop) :
    Nat.card {w // edge w} = Nat.card I - Nat.card {w // ¬edge w} := by
  classical
  let inst := Fintype.ofFinite I
  have h := Fintype.card_subtype_compl (fun w => ¬edge w)
  simpa only [not_not, Nat.card_eq_fintype_card] using h

theorem card_product_boundary {I : ι → Type*} [∀ i, Finite (I i)] (edge : ∀ i, I i → Prop) :
    Nat.card {w : ∀ i, I i // ∃ i, edge i (w i)} =
      (∏ i, Nat.card (I i)) - ∏ i, Nat.card {v // ¬edge i v} := by
  rw [card_bdry, Nat.card_pi]
  congr 1
  exact (Nat.card_congr ((Equiv.subtypeEquivRight (fun _ => not_exists)).trans
    (Equiv.subtypePiEquivPi (p := fun i v => ¬edge i v)))).trans Nat.card_pi

theorem BlockWitness.ball_threshold {X C I : Type*} [PseudoMetricSpace X] [Zero X]
    [ProperSpace X] [Finite C] [Nonempty C] [Finite I] {S : C → Set X}
    {R δ : ℝ} {edge : I → Prop} (b : BlockWitness S R δ I edge) (hR : 0 < R)
    {j : ℕ} (hj : 1 ≤ j) :
    W S (Metric.closedBall 0 R) j ≤ δ ↔ Nat.card I ≤ j := by
  refine W_le_iff_witnesses S (isCompact_closedBall _ _)
    ⟨0,Metric.mem_closedBall_self hR.le⟩ δ b.point b.label b.inside b.separate ?_ hj
  intro x hx
  obtain ⟨w,hw,-⟩ := b.cover _ hx
  exact ⟨w,hw⟩

theorem BlockWitness.sphere_threshold {X C I : Type*} [PseudoMetricSpace X] [Zero X]
    [ProperSpace X] [Finite C] [Nonempty C] [Finite I] {S : C → Set X}
    {R δ : ℝ} {edge : I → Prop} (b : BlockWitness S R δ I edge) (h : ∃ w, edge w)
    {j : ℕ} (hj : 1 ≤ j) :
    W S (Metric.sphere 0 R) j ≤ δ ↔ Nat.card {w // edge w} ≤ j := by
  obtain ⟨u,hu⟩ := h
  refine W_le_iff_witnesses S (isCompact_sphere _ _) ⟨_,b.boundary u hu⟩ δ
    (fun w => b.point w.val) (fun w => b.label w.val) (fun w => b.boundary w.val w.2)
    (fun c v w hv hw => Subtype.ext (b.separate c v.val w.val hv hw)) ?_ hj
  intro x hx
  obtain ⟨w,hw,he⟩ := b.cover x (Metric.sphere_subset_closedBall hx)
  exact ⟨⟨w,he hx⟩, hw⟩

end StructureCompetition.MatrixPolynomial
