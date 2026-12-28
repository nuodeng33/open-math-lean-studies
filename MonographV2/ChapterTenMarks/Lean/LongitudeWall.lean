import PhysicalWallCircles
import CoordinateReplace
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
def profile (x:Slice3):Plane:=(x 1,x 2)
def profileIn (z:Plane):Slice3:=![0,z.1,z.2]
theorem wall_profile (h:Slice3→ℝ) (ha:AnalyticAt ℝ h 0) (hz:h 0=0) (hd:gradient h 0≠0) :
    ∃ g:Plane→ℝ,AnalyticAt ℝ g 0 ∧ g 0=0 ∧
      ∀ᶠ x in 𝓝 (0:Slice3),h x=0 ↔ x 0=g (profile x) :=by
  obtain ⟨C,eq,cs,ca,ia⟩:=radialReplace_chart h 0 0 ha hd
  have cz:C 0=0:=by rw[eq];funext i;fin_cases i <;> simp[radialReplace,hz]
  have ct:0∈C.target:=cz ▸ C.map_source cs
  have iz:C.symm 0=0:=by simpa only [cz] using C.left_inv cs
  have emb:AnalyticAt ℝ profileIn 0:=by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact analyticAt_const
    · exact analyticAt_fst
    · exact analyticAt_snd
  have bz:profileIn 0=0:=by funext i;fin_cases i <;> rfl
  let G:=C.symm ∘ profileIn
  have ag:AnalyticAt ℝ G 0:=(show AnalyticAt ℝ C.symm (profileIn 0) by simpa only [bz,cz] using ia).comp emb
  let g (z:Plane):=G z 0
  have gg: ∀ᶠ z in 𝓝 (0:Plane), C (G z)=profileIn z ∧ G z∈C.source:=by
    filter_upwards [emb.continuousAt.eventually (show C.target∈𝓝 (profileIn 0) by rw[bz];exact C.open_target.mem_nhds ct)] with z zt
    exact ⟨C.right_inv zt,C.map_target zt⟩
  have pc: Continuous profile:=(continuous_apply _).prodMk (continuous_apply _)
  refine ⟨g,(analyticAt_pi_iff.mp ag) 0,?_,?_⟩
  · change C.symm (profileIn 0) 0=0;rw[bz,iz];rfl
  · filter_upwards [C.open_source.mem_nhds cs,pc.continuousAt.eventually gg] with x xs gg
    have e1:(G (profile x)) 1=x 1:=by simpa [eq,radialReplace,profileIn,profile] using congrFun gg.1 1
    have e2:(G (profile x)) 2=x 2:=by simpa [eq,radialReplace,profileIn,profile] using congrFun gg.1 2
    have eh:h (G (profile x))=0:=by simpa [eq,radialReplace,profileIn] using congrFun gg.1 0
    constructor
    · intro hzero
      have Ce:C x=profileIn (profile x):=by rw[eq];funext i;fin_cases i <;> simp[radialReplace,profileIn,profile,hzero]
      exact congrFun (C.injOn xs gg.2 (Ce.trans gg.1.symm)) 0
    · intro hx
      have xe:x=G (profile x):=by funext i;fin_cases i;exact hx;exact e1.symm;exact e2.symm
      exact xe ▸ eh
theorem wall_scalar_factors (g:Plane→ℝ) (ag:AnalyticAt ℝ g 0) (gz:g 0=0):
    ∃ A B:Plane→ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
      ∀ᶠ z in 𝓝 (0:Plane),g z=z.1*A z+z.2*B z:=by
  let G (z:Plane):Slice3:=fun _=>g z
  have aa:AnalyticAt ℝ G 0:=analyticAt_pi_iff.mpr (fun _=>ag)
  have zz:G 0=0:=funext (fun _=>gz)
  obtain ⟨a,b,ha,hb,he⟩:=plane_decompose G aa zz
  refine ⟨fun z=>a z 0,fun z=>b z 0,(analyticAt_pi_iff.mp ha) 0,(analyticAt_pi_iff.mp hb) 0,he.mono ?_⟩
  intro z e;exact congrFun e 0
#print axioms wall_profile
#print axioms wall_scalar_factors
end
end Chapter10.WeakJacobian.Paper.Pert
