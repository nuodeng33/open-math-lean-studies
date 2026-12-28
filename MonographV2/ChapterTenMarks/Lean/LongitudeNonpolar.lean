import LongitudeIncidence
import LongitudeGraph
import ChamberSpecialVertices
import SphereGeometry
import VertexBridge
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
open Perturbed.Chamber Perturbed.Five Chapter10.WeakJacobian.Paper.Pert.ChamberCombinatorics
open StructureCompetition.SevenMarks
noncomputable section
theorem wall_nonpolar_near (h:Slice3→ℝ) (ha:AnalyticAt ℝ h 0) (hz:h 0=0) (hd:gradient h 0≠0):
    ∀ᶠ r in 𝓝 (0:ℝ), 0<r→∀ x∈wallSet h r,0 < (x 1)^2+(x 2)^2 :=by
  obtain ⟨g,_,gz,hg⟩:=wall_profile h ha hz hd
  filter_upwards [sphere_in _ hg] with r hh
  intro hr x hx
  by_contra! neg
  have x1:x 1=0:=by nlinarith[sq_nonneg (x 2),sq_nonneg (x 1)]
  have x2:x 2=0:=by nlinarith[sq_nonneg (x 2),sq_nonneg (x 1)]
  have pz:profile x=0:=Prod.ext x1 x2
  have x0: x 0=0:=((hh x hx.1).mp hx.2).trans ((congrArg g pz).trans gz)
  have rt:=hx.1
  rw[radiusSq,Fin.sum_univ_three,x0,x1,x2] at rt
  nlinarith[sq_pos_of_pos hr]
set_option maxHeartbeats 2000000 in
theorem actual_longitude_vertices_nonpolar :
    ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45)
      (H : Fin 35 → Target → ℝ),
      StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧
      (∀ i,AnalyticAt ℝ (u i) baseR) ∧
      (∀ i,u i baseR=f i) ∧
      (∀ᶠ y in 𝓝 (targetOf baseR), ∀ t, H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), 0<r →
       let W : Fin 35 → Set Slice3 := fun t => wallSet (H t ∘ slice) r
       (∀ t,Nonempty (circleSet r ≃ₜ W t)) ∧
       (∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q}) ∧
       (∀ a b:Fin 35,a<b→∀ x∈W a∩W b,analyticCross (H a ∘ slice) (H b ∘ slice) x) ∧
       ({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770 ∧
       ({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70 ∧
       (allVertices W).ncard=840 ∧
       (∃ G : Fin 35 → circleSet 1 → ℝ, (∀ t, Continuous (G t)) ∧
         (∀ t z s, longitudePoint r z s ∈ W t ↔ s=G t z) ∧
         ∀ t,∀ x∈W t,0<(x 1)^2+(x 2)^2) := by
  obtain ⟨f,hfm,hfr,hfb⟩ := exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (hfr i)
  obtain ⟨g,H,U,hU,hg,hH,haxis,hpat,hy⟩ := real_wall_incidence_axis f u hfm hfr hfb hb ha
  let h : Fin 35 → Slice3 → ℝ := fun t => H t ∘ slice
  have AA(t:Fin 35):AnalyticAt ℝ (h t) 0 := by
    apply AnalyticAt.comp _ slice_analytic
    rw [slice_start];exact (hH t).2
  have ZZ(t:Fin 35): h t 0=0 := by change H t (slice 0)=0;rw [slice_start];exact (hH t).1
  have pp:rankPattern (fun t=>gradient (h t)):=by
    simpa only [h,fun t=>slice_wall_gradient (H t) (hH t).2] using hpat
  have graphs : ∀ᶠ r in 𝓝 (0:ℝ),∀ t,0<r→∃ G:circleSet 1→ℝ, Continuous G ∧
      ∀ z:circleSet 1,∀ s:ℝ,h t (longitudePoint r z s)=0 ↔ s=G z := by
    refine Filter.eventually_all.mpr (fun t=>longitude_wall_graph _ (AA t) (ZZ t) ?_)
    simpa only [h,slice_wall_gradient (H t) (hH t).2] using haxis t
  have pole : ∀ᶠ r in 𝓝 (0:ℝ),∀ t,0<r→∀ x∈wallSet (h t) r,0<(x 1)^2+(x 2)^2 := by
    refine Filter.eventually_all.mpr (fun t=>wall_nonpolar_near _ (AA t) (ZZ t) ?_)
    simpa only [h,slice_wall_gradient (H t) (hH t).2] using haxis t
  have ts:Tendsto slice (𝓝 0) (𝓝 (targetOf baseR)):=by rw [←slice_start];exact slice_analytic.continuousAt.tendsto
  have hall := ts.eventually hy
  refine ⟨f,u,g,H,hfm,hfr,ha,(fun i => (hb i).start),hy.mono (fun _ e => e.2.2.2.2),?_⟩
  filter_upwards [all_wall_circles h AA ZZ pp,links_595 h AA ZZ pp,
    sphere_in _ hall,sphere_in _ (transverse_all_pairs h AA ZZ pp),sphere_in _ (isolated_6405 h AA ZZ pp),graphs,pole]
    with r circ pair incidence tr iso gr pol
  intro hr
  let W : Fin 35→Set Slice3 := fun t => wallSet (H t ∘ slice) r
  have hp : ∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q} := by
    intro a b ab
    obtain ⟨p,q,ne,ze⟩ := pair hr a b ab
    refine ⟨p,q,ne,Eq.trans ?_ ze⟩
    ext x
    change ((radiusSq x=r^2 ∧ h a x=0) ∧ radiusSq x=r^2 ∧ h b x=0) ↔ _
    simp only [mem_ofPred_eq];tauto
  have nozero (x:Slice3)(rad:radiusSq x=r^2):x≠0:=by
    rintro rfl;simp [radiusSq] at rad;exact (sq_pos_of_pos hr).ne rad
  have hc : ∀ a b c:Fin 35,a<b→b<c→eligible a b c→W a∩W b∩W c=∅ := by
    intro a b c ab bc he
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    exact nozero x hx.1.1.1 ((iso x hx.1.1.1 a b c ab bc he).mp ⟨hx.1.1.2,hx.1.2.2,hx.2.2⟩)
  have special : ∀ a b:Fin 35,a<b→(labels3 a∪labels3 b).card<5→∀ x∈W a∩W b,(wallIndices W x).card=4 := by
    intro a b ab small x hx
    have rad : radiusSq x=r^2 := hx.1.1
    have hyx := incidence x rad
    have hh := hyx.2.2.2.2
    have hg' (p : PairIndex) := (hyx.1 p).2
    have hcl := actual_clique u g _ (slice x) hg' hyx.2.1
    have hwalls : ∀ a b c,activeTriple (pairAssignment g (slice x)) a →
      activeTriple (pairAssignment g (slice x)) b → activeTriple (pairAssignment g (slice x)) c →
      a≠b → a≠c → b≠c → (a∪b∪c).card≤4 := by
      intro a b c ha hb hc hab hac hbc
      obtain ⟨i,ri⟩ := tripleLabel_cover a ha.1
      obtain ⟨j,rj⟩ := tripleLabel_cover b hb.1
      obtain ⟨k,rk⟩ := tripleLabel_cover c hc.1
      have zi : h i x = 0 := (hh i).mpr (ri ▸ ha)
      have zj : h j x = 0 := (hh j).mpr (rj ▸ hb)
      have zk : h k x = 0 := (hh k).mpr (rk ▸ hc)
      rw [←ri,←rj,←rk]
      exact wall_unordered h x (iso x rad) (nozero x rad) i j k
        (fun eq => hab (ri.symm.trans (eq ▸ rj)))
        (fun eq => hac (ri.symm.trans (eq ▸ rk)))
        (fun eq => hbc (rj.symm.trans (eq ▸ rk))) zi zj zk
    have hw : wallIndices W x=activeWalls H (slice x) := by
      ext t
      simp only [mem_wallIndices,activeWalls,Finset.mem_filter,Finset.mem_univ,true_and]
      change (radiusSq x=r^2 ∧ H t (slice x)=0) ↔ H t (slice x)=0
      simp [rad]
    rw [hw]
    exact special_vertex4 (pairAssignment g (slice x)) H (slice x) hcl hh hwalls a b ab.ne hx.1.2 hx.2.2 (by omega)
  obtain ⟨h2,h4,ht⟩ := geometry_vertex_count W hp hc special
  choose G cG gG using fun t=>gr t hr
  refine ⟨fun t=>circ t,hp,?_,h2,h4,ht,G,cG,?_,fun t=>pol t hr⟩
  swap
  · intro t z s
    exact ⟨fun e=>(gG t z s).mp e.2,fun e=>⟨longitudePoint_on_sphere _ _ _,(gG t z s).mpr e⟩⟩
  intro a b ab x hx
  exact tr x hx.1.1 (nozero x hx.1.1) a b ab hx.1.2 hx.2.2

#print axioms actual_longitude_vertices_nonpolar
end
end Chapter10.WeakJacobian.Paper.Pert
