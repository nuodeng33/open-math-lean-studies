import BandRegionCount
import ActualGapCount
import ActualSphereDomain
import BandCapBounds
import CapMiddle
import LiftedSphereEq
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
open Bands ChamberCombinatorics StructureCompetition.SevenMarks
open scoped BigOperators
noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

theorem one_component_connected {X:Type*} [TopologicalSpace X]
    (h : Nat.card (ConnectedComponents X)=1) : ConnectedSpace X := by
  obtain ⟨sub,non⟩ := Nat.card_eq_one_iff_unique.mp h
  obtain ⟨q⟩ := non
  induction q using Quotient.inductionOn with
  | h x =>
    have hU : connectedComponent x=univ := by
      apply Set.eq_univ_of_forall
      intro y
      have he : ConnectedComponents.mk x=ConnectedComponents.mk y := sub.elim _ _
      rw [ConnectedComponents.coe_eq_coe] at he
      rw [he];exact mem_connectedComponent
    have hc : IsConnected (univ:Set X) := hU ▸ isConnected_connectedComponent
    exact connectedSpace_iff_univ.mpr hc

theorem cap_connected (G : Fin 35→Bands.C→ℝ) (hc : ∀ i,Continuous (G i)) (b : Bool) :
    IsConnected (bandSet G (.inl b)) := by
  apply isConnected_iff_connectedSpace.mpr
  apply one_component_connected
  rw [Nat.card_congr (capCCEquiv G hc b)]
  exact circle_components_one

attribute [local irreducible] orderedHeight
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem sphere_count_of_graph (r:ℝ) (hr:0<r) (W:Fin 35→Set Slice3) (G:Fin 35→circleSet 1→ℝ)
    (hc : ∀ t,Continuous (G t))
    (hw : ∀ t z s,longitudePoint r z s∈W t ↔ s=G t z)
    (hnp : ∀ t x,x∈W t→0<(x 1)^2+(x 2)^2)
    (hf : ∀ j,(gapHoles G j).Finite ∧ (gapHoles G j).Nonempty)
    (htot : (∑ j:Fin 34,(gapHoles G j).ncard)=980) :
    Nat.card (ConnectedComponents (sphereOffWalls W r))=982 := by
  let A : BandIndex → Set (Cylinder.C×ℝ) := bandSet G
  let north : BandIndex := .inl true
  let south : BandIndex := .inl false
  obtain ⟨M,hn,hs⟩ := true_cap_bounds G hc
  have hd := band_disjoint G
  have ho := band_open G hc
  have hne : north≠south := by decide
  have hdom : Cylinder.liftedDomain r A north south = sphereOffWalls W r := by
    rw [Cylinder.liftedDomain,Cylinder.liftPart_cover,show (⋃ i,A i)=complement G from band_covers G]
    exact (graph_sphere_domain r hr W G hw hnp).symm
  have hcl (i : BandIndex) : IsClopen (Cylinder.relativeLift r A north south i) :=
    Cylinder.relativeLift_clopen r hr A north south i hne hd ho M hn hs
  let E := components_partition (Cylinder.relativeLift r A north south) hcl
    (Cylinder.relativeLift_disjoint r hr A north south hne hd)
    (Cylinder.relativeLift_cover r A north south)
  have hcCap (b : Bool) :
      Nat.card (ConnectedComponents (Cylinder.relativeLift r A north south (.inl b)))=1 := by
    have h := Cylinder.relativeLift_connected r hr A north south (.inl b) (cap_connected G hc b) M hn hs
    letI : ConnectedSpace (Cylinder.relativeLift r A north south (.inl b)) := isConnected_iff_connectedSpace.mp h
    have ee := ConnectedComponents.equivOfIsClopenOfIsConnected
      (U:=fun _ : Unit => (Set.univ : Set (Cylinder.relativeLift r A north south (.inl b)))) (fun _=>isClopen_univ)
      (fun i j he=>(he (Subsingleton.elim i j)).elim) (by ext x;simp) (fun _=>isConnected_univ)
    rw [Nat.card_congr ee,Nat.card_eq_fintype_card];decide +kernel
  have hcMid (j : Fin 34) :
      Nat.card (ConnectedComponents (Cylinder.relativeLift r A north south (.inr j)))=(gapHoles G j).ncard := by
    let he := Cylinder.middleHomeomorph r hr A north south (.inr j) (by simp [north]) (by simp [south])
    rw [Nat.card_congr (ccHomeomorph he.symm),
      Nat.card_congr (midCCEquiv G hc j)]
    exact gap_circle_cc G j (hf j).1 (hf j).2
  haveI (k : BandIndex) : Finite (ConnectedComponents (Cylinder.relativeLift r A north south k)) := by
    apply Nat.finite_of_card_ne_zero
    cases k with
    | inl b => rw [hcCap b];decide
    | inr j =>
      rw [hcMid j,Set.ncard_eq_toFinset_card _ (hf j).1]
      exact Nat.ne_of_gt (Finset.card_pos.mpr (by
        obtain ⟨x,hx⟩ := (hf j).2
        exact ⟨x,(hf j).1.mem_toFinset.mpr hx⟩))
  rw [←hdom,Nat.card_congr E,Nat.card_sigma,Fintype.sum_sum_type]
  simp only [hcCap,hcMid,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,mul_one]
  norm_num
  omega

theorem actual_982_regions :
    ∃ (f:Fin 7→ℝ)(u:Fin 7→Raw45→ℝ)(g:PairIndex→Target→Raw45)(H:Fin 35→Target→ℝ),
      StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧ (∀ i,AnalyticAt ℝ (u i) baseR) ∧
      (∀ i,u i baseR=f i) ∧
      (∀ᶠ y in 𝓝 (targetOf baseR),∀ t,H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ),0<r →
        Nat.card (ConnectedComponents (sphereOffWalls (fun t=>wallSet (H t ∘ slice) r) r))=982 := by
  obtain ⟨f,u,g,H,hfm,hfr,ha,h0,hwall,hr⟩ := actual_gap_count
  refine ⟨f,u,g,H,hfm,hfr,ha,h0,hwall,?_⟩
  filter_upwards [hr] with r h
  intro pos
  obtain ⟨G,hc,hw,hnp,hf,htot⟩ := h pos
  exact sphere_count_of_graph r pos _ G hc hw hnp hf htot

#print axioms actual_982_regions
end
end Chapter10.WeakJacobian.Paper.Pert
