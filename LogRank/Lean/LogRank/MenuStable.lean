module

public import LogRank.Menu

/-! The same rectangle-cover predicate from observations of both
the cells and the strategy outputs with bounded errors. The two
directions of matching allow the observed strategy set to differ
in cardinality from the original one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open StructureCompetition

variable {X Y : Type} [Fintype X] [Fintype Y] {I : Type} [Finite I] [Nonempty I]
    {f : X → Y → Bool} {b : Bool} {k : ℕ} {δ : ℝ} {S : I → Set ℝ} {K : Set ℝ}

/-- The target is observed in both directions. Each original strategy
is covered to tolerance by some observed strategy, and each observed
strategy by some original one. The two choices need not be inverses. -/
structure MenuObservation (f : X → Y → Bool) (b : Bool) (S : I → Set ℝ) (K : Set ℝ)
    (δ : ℝ) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  live : ∀ i, (S i).Nonempty
  target : ∀ x ∈ cellTarget f b, ∃ y ∈ K, dist x y ≤ δ
  original : ∀ y ∈ K, ∃ x ∈ cellTarget f b, dist x y ≤ δ
  retain : ∀ R, ∃ i, ∀ x ∈ rectStrategy f b R, ∃ y ∈ S i, dist x y ≤ δ
  reflect : ∀ i, ∃ R, ∀ y ∈ S i, ∃ x ∈ rectStrategy f b R, dist x y ≤ δ

/-- A test of the observed menu at tolerance t recovers an ordinary
exact cover as soon as t + 2δ < 1. -/
theorem MenuObservation.decode (h : MenuObservation f b S K δ) (hk : 0 < k)
    {t : ℝ} (ht : t + 2*δ < 1) (hw : W S K k ≤ t) : Covers f b k := by
  classical
  obtain ⟨T,hT,hc,hh⟩ := (W_le_iff_closed_nbhd_cover S h.compact h.nonempty hk t).mp hw
  choose R hR using h.reflect
  apply (covers_iff_menu_le f b hk le_rfl zero_lt_one).mpr
  rw [menuError,W_le_iff_closed_nbhd_cover _ (cellTarget_compact f b)
    (cellTarget_nonempty f b) hk]
  refine ⟨T.image R,hT.image R,Finset.card_image_le.trans hc,fun x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := h.target x hx
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hh hy)
  refine Set.mem_iUnion₂.mpr ⟨R i,Finset.mem_image_of_mem _ hi,?_⟩
  change strategyErr (rectStrategy f b) (R i) x ≤ 0
  change strategyErr S i y ≤ t at he
  rw [strategyErr_eq_infDist_S] at he
  rcases hx with rfl | ⟨p,_,rfl⟩
  · rw [strategyErr_eq_infDist_S,rectStrategy,Metric.infDist_zero_of_mem (Set.mem_insert _ _)]
  by_cases hp : p ∈ (R i).val.1 ×ˢ (R i).val.2
  · exact (hit_cell_zero _ hp).le
  have hfar := missed_cell (R i) hp
  rw [strategyErr_eq_infDist_S] at hfar
  have hlow : 1-2*δ ≤ Metric.infDist y (S i) := by
    apply (Metric.le_infDist (h.live i)).mpr
    intro z hz
    obtain ⟨w,hw,hwz⟩ := hR i z hz
    have h₁ := hfar.trans (Metric.infDist_le_dist_of_mem hw)
    rw [dist_comm w z] at hwz
    linarith only [h₁,dist_triangle (cellCode p) y w,dist_triangle y z w,hd,hwz]
  linarith only [hlow,he,ht]

/-- An exact cover costs at most 2δ in the observed menu, accounting
for displacement of both target and attainable points. -/
theorem MenuObservation.encode (h : MenuObservation f b S K δ) (hk : 0 < k)
    (hc : Covers f b k) : W S K k ≤ 2*δ := by
  classical
  obtain ⟨A,B,hc⟩ := hc
  let R (i : Fin k) : LegalRect f b := ⟨(A i,B i),
    fun x hx y hy => (hc x y).mpr ⟨i,hx,hy⟩⟩
  choose u hu using fun i => h.retain (R i)
  have hi : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  apply (W_le_iff_closed_nbhd_cover S h.compact h.nonempty hk _).mpr
  refine ⟨Finset.univ.image u,Finset.univ_nonempty.image u,?_,?_⟩
  · exact Finset.card_image_le.trans (by simp)
  intro y hy
  obtain ⟨x,hx,hxy⟩ := h.original y hy
  have hit : ∃ i, x ∈ rectStrategy f b (R i) := by
    rcases hx with rfl | ⟨p,hp,rfl⟩
    · exact ⟨⟨0,hk⟩,Set.mem_insert _ _⟩
    obtain ⟨i,h₁,h₂⟩ := (hc p.1 p.2).mp hp
    exact ⟨i,Set.mem_insert_of_mem _ ⟨p,⟨h₁,h₂⟩,rfl⟩⟩
  obtain ⟨i,hi⟩ := hit
  obtain ⟨z,hz,hxz⟩ := hu i x hi
  refine Set.mem_iUnion₂.mpr ⟨u i,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  change strategyErr S (u i) y ≤ 2*δ
  rw [strategyErr_eq_infDist_S]
  apply (Metric.infDist_le_dist_of_mem hz).trans
  rw [dist_comm x y] at hxy
  linarith only [dist_triangle y x z,hxy,hxz]

theorem MenuObservation.covers_iff (h : MenuObservation f b S K δ) (hk : 0 < k)
    {t : ℝ} (lo : 2*δ ≤ t) (hi : t + 2*δ < 1) :
    Covers f b k ↔ W S K k ≤ t :=
  ⟨fun hc => (h.encode hk hc).trans lo,h.decode hk hi⟩

/-- Tolerance 1/2 works uniformly for any displacement below 1/4. -/
theorem MenuObservation.half (h : MenuObservation f b S K δ) (hk : 0 < k)
    (hd : δ < 1/4) : Covers f b k ↔ W S K k ≤ 1/2 :=
  h.covers_iff hk (by linarith only [hd]) (by linarith only [hd])

omit [Finite I] [Nonempty I] in
theorem MenuObservation.adaptive (h : MenuObservation f b S K δ) : W_inf S K ≤ 2*δ := by
  obtain ⟨y,hy,he,_⟩ := exists_max_infDist_globalClosure S h.compact h.nonempty
  obtain ⟨x,hx,hxy⟩ := h.original y hy
  have hit : ∃ R, x ∈ rectStrategy f b R := by
    rcases hx with rfl | ⟨⟨a,c⟩,hac,rfl⟩
    · exact ⟨Classical.arbitrary _,Set.mem_insert _ _⟩
    let R : LegalRect f b := ⟨({a},{c}),by
      intro u hu v hv
      obtain rfl : u = a := hu
      obtain rfl : v = c := hv
      exact hac⟩
    exact ⟨R,Set.mem_insert_of_mem _ ⟨(a,c),⟨Set.mem_singleton _,Set.mem_singleton _⟩,rfl⟩⟩
  obtain ⟨R,hR⟩ := hit
  obtain ⟨i,hi⟩ := h.retain R
  obtain ⟨z,hz,hxz⟩ := hi x hR
  rw [← he]
  have hmem : z ∈ globalClosure S := subset_closure (Set.mem_iUnion.mpr ⟨i,hz⟩)
  apply (Metric.infDist_le_dist_of_mem hmem).trans
  rw [dist_comm x y] at hxy
  linarith only [dist_triangle y x z,hxy,hxz]

theorem MenuObservation.gap (h : MenuObservation f b S K δ) (hk : 0 < k)
    (hn : ¬ Covers f b k) :
    1-2*δ ≤ W S K k ∧ 1-4*δ ≤ W S K k - W_inf S K ∧ 1-4*δ ≤ Gamma S K := by
  have hl : 1-2*δ ≤ W S K k :=
    le_of_not_gt fun hlt => hn (h.decode hk (by linarith only [hlt]) le_rfl)
  have hg : 1-4*δ ≤ W S K k - W_inf S K := by linarith only [hl,h.adaptive]
  refine ⟨hl,hg,?_⟩
  change 1-4*δ ≤ W S K 1 - W_inf S K
  linarith only [hg,W_antitone S h.compact h.nonempty le_rfl hk]

end LogRank
