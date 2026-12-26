import Ch4.TaylorDerivative

/-! Chapter 4 §4.7. The roots furnished by the interval calculation
belong to one regular local inverse, including at the center. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Set Metric Filter Topology MatrixCertificates.Dyadic
noncomputable section

def branch (s : Rank32.Shape) (d : Cubic32.Box) (G : V 33 → V 33) (y : V 33) : Prop :=
  G y ∈ Cubic32.domain d ∧ chart s d (G y) = y ∧
  ∃ e : V 33 ≃L[ℝ] V 33,
    HasStrictFDerivAt (chart s d) (e : V 33 →L[ℝ] V 33) (G y) ∧
    HasStrictFDerivAt G (e.symm : V 33 →L[ℝ] V 33) y

theorem compact_domain (d : Cubic32.Box) (hr : 0 ≤ d.radius) :
    IsCompact (Cubic32.domain d) := by
  have h : Cubic32.domain d = closedBall (0 : V 33) (Cubic32.scaled d.radius) := by
    ext x
    rw [mem_closedBall,dist_zero_right]
    have h0 : 0 ≤ Cubic32.scaled d.radius := div_nonneg (by exact_mod_cast hr) I.scale_pos.le
    rw [pi_norm_le_iff_of_nonneg h0]
    simp only [Cubic32.domain,mem_ofPred_eq,Real.norm_eq_abs]
  rw [h]
  exact isCompact_closedBall _ _

theorem injective_box {s : Rank32.Shape} {d : Cubic32.Box}
    (r : Fin 33 → Fin 33 → ℤ) (T : RI 33)
    (hT : ∀ i, (chartShape s (Cubic32.inputJet d) i).slope = T i)
    (hb : ∀ i, rowBound (errI (fun k j => I.point (r k j)) T i) < scale) :
    InjOn (chart s d) (Cubic32.domain d) := by
  intro x hx y hy h
  choose rows hrow heq using fun i => (system_cover_shape s d i).secant x hx y hy
  let S : RM 33 := rows
  have hmem (i j : Fin 33) : (T i j).Mem (S i j) := by
    rw [← hT]
    exact hrow i j
  have he : chart s d x - chart s d y = lin S (x-y) := funext heq
  rw [h,sub_self] at he
  apply sub_eq_zero.mp
  exact injective_of_intervals r hb hmem (he.symm.trans (map_zero _).symm)

theorem continuous_inverse {A U : Set (V 33)} {F G : V 33 → V 33}
    (hA : IsCompact A) (hF : ContinuousOn F A) (hinj : InjOn F A)
    (hu : IsOpen U) (hG : ∀ y ∈ U, G y ∈ A ∧ F (G y) = y) {y : V 33} (hy : y ∈ U) :
    ContinuousAt G y := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let bad := F '' (A \ ball (G y) ε)
  have hb : IsClosed bad :=
    ((hA.diff isOpen_ball).image_of_continuousOn (hF.mono sdiff_subset)).isClosed
  have hn : y ∈ badᶜ := by
    rintro ⟨x,⟨hx,hfar⟩,he⟩
    have heq := hinj hx (hG y hy).1 (he.trans (hG y hy).2.symm)
    exact hfar (heq.symm ▸ mem_ball_self hε)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hy) (hb.isOpen_compl.mem_nhds hn))
  refine ⟨δ,hδ,fun z hz => ?_⟩
  obtain ⟨hzu,hznot⟩ := hs (mem_ball.mpr hz)
  apply mem_ball.mp
  by_contra hfar
  exact hznot ⟨G z,⟨(hG z hzu).1,hfar⟩,(hG z hzu).2⟩

theorem regular_inverse {s : Rank32.Shape} {d : Cubic32.Box}
    (r : Fin 33 → Fin 33 → ℤ) (T : RI 33)
    (hT : ∀ i, (chartShape s (Cubic32.inputJet d) i).slope = T i)
    (hb : ∀ i, rowBound (errI (fun k j => I.point (r k j)) T i) < scale)
    (hr : 0 ≤ d.radius) {U : Set (V 33)} (hu : IsOpen U)
    (h : ∀ y ∈ U, ∃ x ∈ Cubic32.domain d, chart s d x = y) :
    ∃ G : V 33 → V 33, ∀ y ∈ U, branch s d G y := by
  have all : ∀ y, ∃ x, y ∈ U → x ∈ Cubic32.domain d ∧ chart s d x = y := by
    intro y
    by_cases hy : y ∈ U
    · obtain ⟨x,hx⟩ := h y hy
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (hy h').elim⟩
  choose G hG using all
  have hF : ContinuousOn (chart s d) (Cubic32.domain d) := by
    intro x hx
    obtain ⟨_,he⟩ := regular_chart s hx r T hT hb
    exact he.continuousAt.continuousWithinAt
  have hinj := injective_box r T hT hb
  refine ⟨G,fun y hy => ?_⟩
  obtain ⟨hx,he⟩ := hG y hy
  obtain ⟨e,hD⟩ := regular_chart s hx r T hT hb
  have hcont := continuous_inverse (compact_domain d hr) hF hinj hu hG hy
  exact ⟨hx,he,e,hD,HasStrictFDerivAt.of_local_left_inverse hcont hD
    (by filter_upwards [hu.mem_nhds hy] with z hz;exact (hG z hz).2)⟩

def center : V 33 := fun i => if i.val = 31 ∨ i.val = 32 then 1 else 0

theorem branch_of_data (s : Rank32.Shape) (d : Cubic32.Box)
    (target : Fin 33 → ℤ) (eta eb rb lb : ℤ)
    (r : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb * scale + rb * eta + lb * d.radius ≤ d.radius * scale)
    (hcenter : ∀ i, chartShape s (Cubic32.cp d) i = fc i)
    (hjac : ∀ i, (chartShape s (Cubic32.inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j => I.point (r k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j => I.point (r i j))
      (fun j => fc j + -(I.point (target j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j => I.point (r i j)) ≤ rb)
    (ht : ∀ i, Cubic32.scaled (target i) = center i) :
    ∃ G : V 33 → V 33, ∀ y ∈ ball center (Cubic32.scaled eta), branch s d G y := by
  apply regular_inverse r ji hjac (fun i => (boundJ i).trans_lt hL) hrad isOpen_ball
  intro y hy
  let R : RM 33 := fun i j => Cubic32.scaled (r i j)
  have hh := roots_of_raw (chart s d) center
    (fun i => (chartShape s (Cubic32.inputJet d) i).val)
    (fun j => fc j + -(I.point (target j))) (fun k j => I.point (r k j)) ji R
    d.radius eta eb rb lb hrad heta he hrb hl hL room (fun _ _ => I.mem_point _)
  have hdom : {x : V 33 | ‖x‖ ≤ Cubic32.scaled d.radius} = Cubic32.domain d := by
    ext x
    change ‖x‖ ≤ Cubic32.scaled d.radius ↔ ∀ j, |x j| ≤ Cubic32.scaled d.radius
    have hn : 0 ≤ Cubic32.scaled d.radius := div_nonneg (by exact_mod_cast hrad) I.scale_pos.le
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) hn)
  have hf (i : Fin 33) : Covers {x : V 33 | ‖x‖ ≤ Cubic32.scaled d.radius}
      (⟨(chartShape s (Cubic32.inputJet d) i).val, ji i⟩ : Jet 33)
      (fun x => chart s d x i) := by
    rw [← hjac,hdom]
    exact system_cover_shape s d i
  have hc (i : Fin 33) :
      (fc i + -(I.point (target i))).Mem (chart s d 0 i - center i) := by
    rw [← hcenter,← ht]
    exact (system_center_shape s d i).add (I.mem_point _).neg
  have hnear (i : Fin 33) : |center i - y i| ≤ Cubic32.scaled eta := by
    rw [←Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans ((dist_comm _ _).trans_le (mem_ball.mp hy).le)
  obtain ⟨w,hw,heq⟩ := hh hf hc boundJ boundC boundR y hnear
  exact ⟨w,by rw [← hdom];exact hw,heq⟩

#print axioms branch
#print axioms compact_domain
#print axioms injective_box
#print axioms continuous_inverse
#print axioms regular_inverse
#print axioms center
#print axioms branch_of_data
end
end MultiplicationBudget.DropUnion.LowFlags
