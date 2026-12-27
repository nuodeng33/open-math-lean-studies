module

public import PolygonXC.Strategies

/-! Attainment for menus on arbitrary compact sets of target columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set

namespace Library

variable {n w j : ℕ} {K : Set (Fin n → ℝ)}

/-- A particular list must cover each target at distance at most t.
Both the chosen entry and its readout may depend on the target. -/
def Covers (K : Set (Fin n → ℝ)) (t : ℝ) (D : Fin j → Dict n w) : Prop :=
  ∀ x ∈ K, ∃ i a, dist x (readout (D i) a) ≤ t

theorem closed_covers (K : Set (Fin n → ℝ)) (t : ℝ) :
    IsClosed {D : Fin j → Dict n w | Covers K t D} := by
  let R (x : Fin n → ℝ) (i : Fin j) :=
    {p : (Fin j → Dict n w) × Coef w | dist x (readout (p.1 i) p.2) ≤ t}
  have hc (x i) : IsClosed (R x i) := by
    apply isClosed_le _ continuous_const
    unfold readout
    fun_prop
  have eq : {D : Fin j → Dict n w | Covers K t D} =
      ⋂ x ∈ K, ⋃ i : Fin j, Prod.fst '' R x i := by
    ext D
    simp only [mem_ofPred_eq, Covers,mem_iInter,mem_iUnion,mem_image,Prod.exists,R]
    simp
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iUnion_of_finite fun i => isClosedMap_fst_of_compactSpace _ (hc x i)

def error (K : Set (Fin n → ℝ)) (w j : ℕ) :=
  W (strategy (n := n) (r := w)) K j

theorem exists_cover_above (hc : IsCompact K)
    (hj : 1 ≤ j) {t : ℝ} (ht : error K w j < t) :
    ∃ D : Fin j → Dict n w, Covers K t D := by
  classical
  let _ : Nonempty (Dict n w) := ⟨fun _ _ => ⟨0,le_rfl,zero_le_one⟩⟩
  let S := strategy (n := n) (r := w)
  obtain ⟨_, ⟨T, hT, hcard, rfl⟩, he⟩ :=
    exists_lt_of_csInf_lt (W_set_nonempty S K hj) ht
  have htne : Nonempty ↥T := hT.to_subtype
  have hcard' : Fintype.card ↥T ≤ j := by simpa using hcard
  let e := (Fintype.equivFin ↥T).toEmbedding.trans (Fin.castLEEmb hcard')
  let D : Fin j → Dict n w := fun i => (Function.invFun e i).val
  have hd (x : ↥T) : D (e x) = x.val :=
    congrArg Subtype.val (Function.leftInverse_invFun e.injective x)
  refine ⟨D,fun x hx => ?_⟩
  obtain ⟨d,hd',hmin⟩ := Finset.exists_mem_eq_inf' hT (fun d => strategyErr S d x)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := (compact_strategy d).exists_infDist_eq_dist (strategy_ne d) x
  refine ⟨e ⟨d,hd'⟩,a,?_⟩
  rw [hd]
  change dist x (readout d a) ≤ t
  rw [←ha, ←strategyErr_eq_infDist_S]
  exact (show strategyErr S d x ≤ menuErr S K T hT from
    hmin.ge.trans (menuPointErr_le_menuErr S hc T hT hx)).trans he.le

theorem attain (hc : IsCompact K) (w : ℕ) (hj : 1 ≤ j) :
    ∃ D : Fin j → Dict n w, Covers K (error K w j) D := by
  classical
  let E := error K w j
  let T (t : Ioi E) := {D : Fin j → Dict n w | Covers K t.val D}
  have closed (t : Ioi E) : IsClosed (T t) := closed_covers _ _
  have hdir : Directed (· ⊇ ·) T := by
    intro a b
    let c : Ioi E := ⟨min a.val b.val,lt_min a.property b.property⟩
    have aux (d : Ioi E) (h : c.val ≤ d.val) : T d ⊇ T c := by
      intro D hD x hx
      obtain ⟨i,v,hv⟩ := hD x hx
      exact ⟨i,v,hv.trans h⟩
    exact ⟨c,aux a (min_le_left _ _),aux b (min_le_right _ _)⟩
  obtain ⟨D,hD⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
    (fun t => exists_cover_above hc hj t.property) (fun t => (closed t).isCompact) closed
  let _ : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  refine ⟨D,fun x hx => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image
    (fun i => Metric.infDist x (strategy (D i))) Finset.univ_nonempty
  obtain ⟨_,⟨v,rfl⟩,hv⟩ :=
    (compact_strategy (D i)).exists_infDist_eq_dist (strategy_ne (D i)) x
  refine ⟨i,v,?_⟩
  rw [←hv]
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have h : Covers K t D := mem_iInter.mp hD ⟨t,ht⟩
  obtain ⟨k,a,ha⟩ := h x hx
  exact (hi k (Finset.mem_univ _)).trans
    ((Metric.infDist_le_dist_of_mem (show readout (D k) a ∈ strategy (D k) from
      mem_range_self _)).trans ha)

theorem error_le_of_covers (hc : IsCompact K) (hn : K.Nonempty) (hj : 1 ≤ j)
    {D : Fin j → Dict n w} {t : ℝ} (hD : Covers K t D) : error K w j ≤ t := by
  classical
  let _ : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  let T := Finset.univ.image D
  let S := strategy (n := n) (r := w)
  have ht : T.Nonempty := Finset.univ_nonempty.image _
  have hcard : T.card ≤ j := Finset.card_image_le.trans (by simp)
  refine (W_le_menuErr S hc hn T ht hcard).trans ((menuErr_le_iff S hn T ht _ hc).mpr ?_)
  intro x hx
  obtain ⟨i,a,ha⟩ := hD x hx
  have hi : D i ∈ T := Finset.mem_image_of_mem D (Finset.mem_univ _)
  refine (Finset.inf'_le (f := fun d => strategyErr S d x) hi).trans ?_
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem (show readout (D i) a ∈ S (D i) from
    mem_range_self _)).trans ha

end Library

end FixedXC
