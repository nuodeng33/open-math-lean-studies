import CurvePair
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
noncomputable section
theorem sphere_in (U:Set Slice3) (h:U∈𝓝 (0:Slice3)) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ x:Slice3, radiusSq x=r^2→x∈U := by
  obtain ⟨d,hd,db⟩:=Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with r hr
  intro x hx
  apply db
  rw [Metric.mem_ball,dist_zero_right]
  rw [Metric.mem_ball,dist_zero_right] at hr
  apply lt_of_le_of_lt _ hr
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg r)).2
  intro i
  have hsum : (x i)^2 ≤ radiusSq x := Finset.single_le_sum (f:=fun j=> (x j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  rw [hx] at hsum
  simpa only [Real.norm_eq_abs] using (sq_le_sq.mp hsum)
def axisMap (k:Fin 3) (t:ℝ) : Slice3 := t • basisVec k
theorem axis_at (k i:Fin 3) (t:ℝ) : axisMap k t i=if i=k then t else 0 := by
  by_cases h:i=k <;> simp [axisMap,basisVec,h]
theorem chart_pair_link (C:OpenPartialHomeomorph Slice3 Slice3) (cs:(0:Slice3)∈C.source)
    (cz:C 0=0) (ca:AnalyticAt ℝ C 0) (ia:AnalyticAt ℝ C.symm 0) (k:Fin 3) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0<r → ∃ p q:Slice3, p≠q ∧
      {x:Slice3 | radiusSq x=r^2 ∧ ∀ i:Fin 3, i≠k→C x i=0}={p,q} := by
  let B:=axisMap k
  have bz:B 0=0:=zero_smul _ _
  have ba:AnalyticAt ℝ B 0 := analyticAt_id.smul analyticAt_const
  have ct:(0:Slice3)∈C.target:=by simpa only [cz] using C.map_source cs
  have iz:C.symm 0=0:=by simpa only [cz] using C.left_inv cs
  let g:=C.symm ∘ B
  have gz:g 0=0:=by simp only [g,Function.comp_apply,bz,iz]
  have ag:AnalyticAt ℝ g 0:=(show AnalyticAt ℝ C.symm (B 0) by rwa [bz]).comp ba
  have BT:{t:ℝ | B t∈C.target}∈𝓝 (0:ℝ):=ba.continuousAt.eventually (C.open_target.mem_nhds (bz ▸ ct))
  have ge : (fun t=>C (g t)) =ᶠ[𝓝 (0:ℝ)] B := Filter.Eventually.mono BT fun _ ht => C.right_inv ht
  have nz:deriv g 0≠0:=by
    intro hn
    have hG : HasDerivAt g (0:Slice3) 0 := hn ▸ ag.differentiableAt.hasDerivAt
    have ca':DifferentiableAt ℝ C (g 0) := by rw [gz];exact ca.differentiableAt
    have hC:=ca'.hasFDerivAt.comp_hasDerivAt 0 hG
    have hB : HasDerivAt B (0:Slice3) 0 := by simpa only [map_zero] using hC.congr_of_eventuallyEq ge.symm
    let proj:= (ContinuousLinearMap.proj (R:=ℝ) k : Slice3→L[ℝ]ℝ)
    have hp:=proj.hasFDerivAt.comp_hasDerivAt 0 hB
    have e : (proj ∘ B)=(fun x:ℝ=>x) := by funext t; change axisMap k t k=t; simp [axis_at]
    rw [e,map_zero] at hp
    have :=hp.unique (hasDerivAt_id' (0:ℝ))
    norm_num at this
  obtain ⟨V,vo,vz,vsub,tw⟩:=two_radial_params g ag gz nz _ BT
  have hVk : {x:Slice3 | C x k∈V}∈𝓝 (0:Slice3) := by
    have ht:=((continuous_apply k).continuousAt.comp ca.continuousAt)
    apply ht.eventually
    change V∈𝓝 (C 0 k);rw [cz];exact vo.mem_nhds vz
  filter_upwards [tw,sphere_in _ (Filter.inter_mem (C.open_source.mem_nhds cs) hVk)] with r ht inside
  intro hr
  obtain ⟨a,b,ab,E⟩:=ht hr
  have sa:a∈V ∧ radiusSq (g a)=r^2 := by change a∈{t∈V | radiusSq (g t)=r^2};rw [E];simp
  have sb:b∈V ∧ radiusSq (g b)=r^2 := by change b∈{t∈V | radiusSq (g t)=r^2};rw [E];simp
  have right (t:ℝ) (ht:t∈V) : C (g t)=B t:=C.right_inv (vsub ht)
  have sides (t:ℝ) (ht:t∈V) : ∀ i:Fin 3,i≠k→C (g t) i=0 := by
    intro i hi;rw [right _ ht];exact (axis_at k i t).trans (by simp [hi])
  refine ⟨g a,g b,fun h=>ab ?_,?_⟩
  · have e:=congrArg (fun x:Slice3=>C x k) h
    simpa [right _ sa.1,right _ sb.1,B,axis_at] using e
  · ext x
    simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨rad,h⟩
      obtain ⟨xs,xv⟩:=inside x rad
      have bx : C x=B (C x k):=by
        funext i;unfold B;rw [axis_at];split_ifs with e
        · rw [e]
        · exact h i e
      have gx:g (C x k)=x := by change C.symm (B (C x k))=x;rw [←bx,C.left_inv xs]
      have z:C x k∈{t∈V | radiusSq (g t)=r^2}:=⟨xv,by rwa [gx]⟩
      rw [E] at z
      rcases z with z|z
      · exact Or.inl (gx.symm.trans (congrArg g z))
      · exact Or.inr (gx.symm.trans (congrArg g z))
    · rintro (rfl|rfl)
      · exact ⟨sa.2,sides a sa.1⟩
      · exact ⟨sb.2,sides b sb.1⟩
#print axioms chart_pair_link
end
end Chapter10.WeakJacobian.Paper.Pert
