module

public import ARealIndexLocal.PolarCutSurj
public import ARealIndexLocal.PolarDerivative
public import ARealIndexLocal.FixedBoundary

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Finset Filter Topology unitInterval
open MultiplicationBudget.AEndWinding
open scoped BigOperators
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem pairC_cont : Continuous pairC := by
  have he : pairC=fun v : ℝ × ℝ => (v.1:ℂ)+(v.2:ℂ)*Complex.I := by
    funext v; apply Complex.ext <;> simp [pairC,Complex.mul_re,Complex.mul_im]
  rw [he]
  fun_prop

theorem polarPull_contOn (F : (ℝ × ℝ) → ℝ) (a b θ : ℝ)
    (hsm : ∀ p, a≤rad2 p → rad2 p≤b → ContDiffAt ℝ 2 F p) (ha : 0<a) :
    ContinuousOn (polarPull F) (AIndexGeometry.box a b θ (θ+2*Real.pi)) := by
  intro q hq
  have hr := ha.trans_le hq.1
  have hrad : rad2 (polarMap q)=q.1 := polar_rad _ _ hr.le
  have hcont := planeField_contAt F (polarMap q) (hsm _ (by rw [hrad]; exact hq.1) (by rw [hrad]; exact hq.2.1))
  have hp : Continuous polarMap := by unfold polarMap polar; fun_prop
  have H : ContinuousAt (pairC ∘ planeField F ∘ polarMap) q :=
    pairC_cont.continuousAt.comp (hcont.comp hp.continuousAt)
  exact H.continuousWithinAt

theorem polar_annular_index_sum (F : (ℝ × ℝ) → ℝ) (a b θ : ℝ) (ha : 0<a) (hab : a<b)
    (hfin : {p : ℝ × ℝ | a≤rad2 p ∧ rad2 p≤b ∧ planeField F p=0}.Finite)
    (hsm : ∀ p, a≤rad2 p → rad2 p≤b → ContDiffAt ℝ 2 F p)
    (hinner : ∀ t, planeField F (polar a t)≠0)
    (houter : ∀ t, planeField F (polar b t)≠0)
    (hseam : ∀ r>0, a≤r → r≤b → planeField F (polar r θ)≠0 ∧ planeField F (polar r (θ+2*Real.pi))≠0)
    (K : ℝ × ℝ → ℤ)
    (hloc : ∀ q, a<q.1 → q.1<b → θ<q.2 → q.2<θ+2*Real.pi → planeField F (polarMap q)=0 →
      AIndexGeometry.hasLocalIndex (polarPull F) q (K (polarMap q)))
    (hcO : Continuous (planarLoopVector F b θ)) (hnO : ∀ t, planarLoopVector F b θ t≠0)
    (heO : planarLoopVector F b θ 1=planarLoopVector F b θ 0)
    (hcI : Continuous (planarLoopVector F a θ)) (hnI : ∀ t, planarLoopVector F a θ t≠0)
    (heI : planarLoopVector F a θ 1=planarLoopVector F a θ 0) :
    ∑ p ∈ hfin.toFinset, K p =
      loopWinding (pairLoop _ hcO hnO heO)-loopWinding (pairLoop _ hcI hnI heI) := by
  obtain ⟨Z,hZ,hzero⟩ := polar_zero_finset F a b θ ha hab hfin hinner houter hseam
  have hper (r : ℝ) (_ : r∈Icc a b) : polarPull F (r,θ+2*Real.pi)=polarPull F (r,θ) := by
    change pairC (planeField F (polar r (θ+2*Real.pi)))=pairC (planeField F (polar r θ))
    rw [polar_periodic]
  have hlocal (q : ℝ × ℝ) (hq : q∈Z) : AIndexGeometry.hasLocalIndex (polarPull F) q (K (polarMap q)) := by
    obtain ⟨hqa,hqb,hqθ,hqθ'⟩ := hZ q hq
    have hbox : q∈AIndexGeometry.box a b θ (θ+2*Real.pi) := ⟨hqa.le,hqb.le,hqθ.le,hqθ'.le⟩
    exact hloc q hqa hqb hqθ hqθ' ((polarPull_eq_zero _ _).mp ((hzero q hbox).mpr hq))
  obtain ⟨outer,inner,ho,hi,hcyl⟩ := AIndexGeometry.cylinder_index_sum (polarPull F) a b θ hab Z hZ
    (polarPull_contOn F a b θ hsm ha) hzero hper (fun q => K (polarMap q)) hlocal
  have hout : loopWinding outer=loopWinding (pairLoop _ hcO hnO heO) := by
    apply same_map_winding
    intro t
    rw [ho]
    exact grid_phase_pair (planarLoopVector F b θ t) (hnO t)
  have hin : loopWinding inner=loopWinding (pairLoop _ hcI hnI heI) := by
    apply same_map_winding
    intro t
    rw [hi]
    exact grid_phase_pair (planarLoopVector F a θ t) (hnI t)
  have hmap : Z.image polarMap=hfin.toFinset := by
    ext p
    rw [Finset.mem_image,hfin.mem_toFinset]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hqa,hqb,hqθ,hqθ'⟩ := hZ q hq
      have hp : 0<q.1 := ha.trans hqa
      have hbox : q∈AIndexGeometry.box a b θ (θ+2*Real.pi) := ⟨hqa.le,hqb.le,hqθ.le,hqθ'.le⟩
      change a≤rad2 (polarMap q) ∧ rad2 (polarMap q)≤b ∧ planeField F (polarMap q)=0
      rw [show rad2 (polarMap q)=q.1 from polar_rad _ _ hp.le]
      exact ⟨hqa.le,hqb.le,(polarPull_eq_zero _ _).mp ((hzero q hbox).mpr hq)⟩
    · rintro ⟨hpa,hpb,hp0⟩
      have havoid (r : ℝ) (hr : 0<r) : polar r θ≠p := by
        intro hp
        have he : r=rad2 p := by rw [←hp,polar_rad _ _ hr.le]
        exact (hseam r hr (he.symm ▸ hpa) (he.symm ▸ hpb)).1 (hp.symm ▸ hp0)
      obtain ⟨υ,hυ,hp⟩ := polar_open_cut_repr p θ (ha.trans_le hpa) havoid
      let q := (rad2 p,υ)
      have hbox : q∈AIndexGeometry.box a b θ (θ+2*Real.pi) := ⟨hpa,hpb,hυ.1.le,hυ.2.le⟩
      have hq : q∈Z := (hzero q hbox).mp ((polarPull_eq_zero _ _).mpr (by change planeField F (polar (rad2 p) υ)=0; rw [hp]; exact hp0))
      exact ⟨q,hq,hp⟩
  have hinj : ∀ q∈Z, ∀ q'∈Z, polarMap q=polarMap q' → q=q' := by
    intro q hq q' hq' he
    exact polar_inj_open_cut θ ⟨ha.trans (hZ q hq).1,(hZ q hq).2.2⟩ ⟨ha.trans (hZ q' hq').1,(hZ q' hq').2.2⟩ he
  rw [←hmap,Finset.sum_image hinj,←hcyl,hout,hin]

end
end MultiplicationBudget.ARealIndexLocal
