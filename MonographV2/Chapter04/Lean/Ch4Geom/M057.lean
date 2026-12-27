module
public import Ch4Geom.M056
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic
public import Ch4Geom.M042
public import Ch4Geom.M054
public import Ch4Geom.M041
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Source BDivisorResidualTransverse
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 900000

theorem literalCanonical_derivative_gate (p:Point33) (u:GatePoint25) (W:GatePoint25→L[ℝ]Point33)
    (hW:HasStrictFDerivAt (fun v=>literalCanonicalInput v p) W u)
    (i:Fin 25) (v:GatePoint25):W v (Fin.castAdd 8 i)=v i:=by
  let q:Point33→L[ℝ]ℝ:=ContinuousLinearMap.proj (Fin.castAdd 8 i)
  have h:=q.hasStrictFDerivAt.comp u hW
  have he:(fun x=>q (literalCanonicalInput x p))=(fun x:GatePoint25=>x i):=by
    funext x;exact Fin.append_left x _ i
  rw [he] at h
  exact DFunLike.congr_fun (h.hasFDerivAt.unique
    (ContinuousLinearMap.proj i : GatePoint25→L[ℝ]ℝ).hasFDerivAt) v

theorem literalResidual_derivative_pivot (p:Point33) (u:GatePoint25) (D:GatePoint25→L[ℝ]Point33)
    (hD:HasStrictFDerivAt (literalResidual33 p) D u) (i:Fin 8) (v:GatePoint25):
    D v (normPivotIndex .product20 i)=0:=by
  let q:Point33→L[ℝ]ℝ:=ContinuousLinearMap.proj (normPivotIndex .product20 i)
  have h:=q.hasStrictFDerivAt.comp u hD
  have he:(fun x=>q (literalResidual33 p x))=(fun _:GatePoint25=>(0:ℝ)):=
    funext (fun x=>literalResidual_pivot_zero p x i)
  rw [he] at h
  exact DFunLike.congr_fun (h.hasFDerivAt.unique (hasStrictFDerivAt_const (0:ℝ) u).hasFDerivAt) v

/-- Actual 25-dimensional literal B residual at the original generic
target is transverse. The full incidence derivative is the genuine
33-parameter rational-polynomial derivative, not a conditional rank input. -/
theorem literalResidual25_transverse (p:Point33) (u:GatePoint25)
    (hi:AlgebraicIndependent ℚ p) (hz:literalResidual25 p u=0):
    ∃ A:GatePoint25≃L[ℝ](Nonpivot25 .product20→ℝ),
      HasStrictFDerivAt (literalResidual25 p) A.toContinuousLinearMap u:=by
  classical
  have he:literalDivisorIncidence33 (literalCanonicalInput u p)=p:=
    sub_eq_zero.mp ((literalResidual25_zero_iff p u).mp hz)
  obtain ⟨L,hL⟩:=strictLiteralDivisorIncidence33 (literalCanonicalInput u p) (he.symm ▸ hi)
  obtain ⟨W,hW⟩:=literalCanonicalInput_derivative p u
  let D:=L.toContinuousLinearMap.comp W
  have hD:HasStrictFDerivAt (literalResidual33 p) D u:=(hL.comp u hW).sub_const p
  let A:GatePoint25→L[ℝ](Nonpivot25 .product20→ℝ):=
    ContinuousLinearMap.pi (fun j=>(ContinuousLinearMap.proj j.val : Point33→L[ℝ]ℝ).comp D)
  have hA:HasStrictFDerivAt (literalResidual25 p) A u:=by
    apply hasStrictFDerivAt_pi'.mpr
    intro j
    exact (ContinuousLinearMap.proj j.val : Point33→L[ℝ]ℝ).hasStrictFDerivAt.comp u hD
  have hker:∀ v:GatePoint25,A v=0→v=0:=by
    intro v hv
    have hDv:D v=0:=by
      funext j
      by_cases hj:j∈Set.range (normPivotIndex .product20)
      · obtain ⟨i,rfl⟩:=hj
        exact literalResidual_derivative_pivot p u D hD i v
      · exact congrFun hv ⟨j,hj⟩
    have hWv:W v=0:=by
      change L (W v)=0 at hDv
      exact L.injective (hDv.trans (map_zero L).symm)
    funext i
    rw [←literalCanonical_derivative_gate p u W hW i v,hWv]
    rfl
  have hAI:Function.Injective A:=by
    intro a b h
    have h':A (a-b)=0:=by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (hker _ h')
  have hdim:Module.finrank ℝ GatePoint25=Module.finrank ℝ (Nonpivot25 .product20→ℝ):=by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,normNonpivot_card]
  let e:GatePoint25≃L[ℝ](Nonpivot25 .product20→ℝ):=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hAI,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hAI⟩).toContinuousLinearEquiv
  exact ⟨e,hA⟩

#print axioms literalResidual25_transverse
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source LocalTransverseZeroLinearization
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Replace an actual transverse zero by its exact derivative on a smaller
ball, without changing the outer boundary or introducing a zero in the annulus.
This uses the genuine derivative, not a degree classification hypothesis. -/
theorem transverse_zero_linearization_on (f : E → F) (L : E ≃L[ℝ] F)
    (R : ℝ) (hR : 0 < R) (hf : ContinuousOn f (closedBall (0:E) R)) (h0 : f 0 = 0)
    (hder : HasFDerivAt f L.toContinuousLinearMap 0) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∃ g : E → F, ContinuousOn g (closedBall (0:E) R) ∧
        (∀ x, r ≤ ‖x‖ → g x = f x) ∧
        (∀ x, ‖x‖ ≤ r / 2 → g x = L x) ∧
        (∀ x, ‖x‖ ≤ r → (g x = 0 ↔ x = 0)) := by
  let C : ℝ := ‖L.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hlo (x : E) : ‖x‖ ≤ C * ‖L x‖ := by
    calc ‖x‖ = ‖L.symm (L x)‖ := by rw [L.symm_apply_apply]
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ :=
        L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C * ‖L x‖ := by dsimp [C]; nlinarith [norm_nonneg (L x)]
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hder)
  have he := (Asymptotics.isLittleO_iff.mp ho) (show 0 < 1/(2*C) by positivity)
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff_ball.mp he
  let r := min (d/2) (R/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrd : r < d := (min_le_left _ _).trans_lt (by linarith)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  let t : E → ℝ := fun x => max 0 (min 1 (2 - 2*‖x‖/r))
  let g : E → F := fun x => L x + (1 - t x) • (f x - L x)
  have ht : Continuous t := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul continuous_norm).div_const r)))
  have hg : ContinuousOn g (closedBall (0:E) R) := L.continuous.continuousOn.add
    ((continuous_const.sub ht).continuousOn.smul (hf.sub L.continuous.continuousOn))
  refine ⟨r,hr,hrR,g,hg,?_,?_,?_⟩
  · intro x hx
    have hb : 2 - 2*‖x‖/r ≤ 0 := by
      have hh := (le_div_iff₀ hr).mpr (show 2*r ≤ 2*‖x‖ by linarith)
      linarith
    have ht0 : t x=0 := max_eq_left ((min_le_right _ _).trans hb)
    simp [g,ht0]
  · intro x hx
    have hb : 1 ≤ 2 - 2*‖x‖/r := by
      have hh := (div_le_iff₀ hr).mpr (show 2*‖x‖ ≤ 1*r by linarith)
      linarith
    have ht1 : t x=1 := by dsimp [t]; rw [min_eq_left hb,max_eq_right (by norm_num)]
    simp [g,ht1]
  · intro x hx
    constructor
    · intro hgz
      have hball : x∈ball (0:E) d := by
        rw [mem_ball,dist_zero_right]
        exact hx.trans_lt hrd
      have hsmall := hs x hball
      simp only [zero_add,h0,sub_zero,ContinuousLinearEquiv.coe_coe] at hsmall
      have htn : 0 ≤ t x := le_max_left _ _
      have htu : t x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      have hdiff : L x = -((1-t x) • (f x - L x)) := by
        apply eq_neg_of_add_eq_zero_left
        exact hgz
      have hnorm : ‖L x‖ ≤ ‖f x-L x‖ := by
        calc ‖L x‖ = ‖-((1-t x) • (f x - L x))‖ := congrArg norm hdiff
          _ = (1-t x)*‖f x-L x‖ := by
            rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
          _ ≤ ‖f x-L x‖ := mul_le_of_le_one_left (norm_nonneg (f x-L x)) (by linarith)
      have hlin : ‖x‖ ≤ C * ((1/(2*C)) * ‖x‖) :=
        (hlo x).trans (mul_le_mul_of_nonneg_left (hnorm.trans hsmall) hC.le)
      have hid : C * ((1/(2*C)) * ‖x‖) = ‖x‖/2 := by field_simp [hC.ne']
      rw [hid] at hlin
      exact norm_eq_zero.mp (by linarith [norm_nonneg x])
    · rintro rfl
      simp [g,h0]
#print axioms transverse_zero_linearization_on
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ActualChartPhysicalRelinearization
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- Exact affine-germ-preserving relocation in a genuine chart ball of the actual union. Here the
chart and its fibre trivialization must be constructed from the original
relative chart; the conclusion is an explicit modified physical section,
not existence of a global section from an assumed Euler class. -/
theorem linearize_actual_union_flat_patch
    (w : FlatActualUnionPoint→E32) (hw : Continuous w)
    (hperp : ∀ P,matVec33 P.val (w P)=0)
    (hD : ∀ P, P.val∈Gr8Pi31→w P=e32)
    (y : FlatLocal25) {r : ℝ} (hr:0<r)
    (P : FlatLocal25→FlatActualUnionPoint) (ψ : FlatActualUnionPoint→FlatLocal25)
    (T : Set FlatActualUnionPoint) (hT : T=P '' closedBall y r) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈closedBall y r,ψ (P z)=z)
    (hboundary:∀ R∈frontier T, ‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (v : FlatLocal25→FlatLocal25) (hv : ContinuousOn v (closedBall y r))
    (hV : ∀ z∈closedBall y r,v z=0↔z=y)
    (L : FlatLocal25 ≃L[ℝ] FlatLocal25) (hder:HasFDerivAt (fun u=>v (y+u)) L.toContinuousLinearMap 0)
    (decode : FlatLocal25×FlatLocal25→E32)
    (hd : ContinuousOn decode {p | p.1∈closedBall y r})
    (hdp : ∀ z∈closedBall y r,∀ k,matVec33 (P z).val (decode (z,k))=0)
    (hdz : ∀ z∈closedBall y r,∀ k,decode (z,k)=0↔k=0)
    (he : ∀ z∈closedBall y r,decode (z,v z)=w (P z)) :
    ∃ w' : FlatActualUnionPoint→E32, Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R=0↔R=P y) ∧
      (∃ ε>0,∀ z,‖z-y‖≤ε→w' (P z)=decode (z,L (z-y))) := by
  classical
  have h0:v (y+0)=0:=by rw [add_zero];exact (hV y (mem_closedBall_self hr.le)).mpr rfl
  have hmap:MapsTo (fun u:FlatLocal25=>y+u) (closedBall 0 r) (closedBall y r):=by
    intro u hu
    rw [mem_closedBall,dist_eq_norm] at hu ⊢
    simpa only [sub_zero,add_sub_cancel_left] using hu
  have hvc:ContinuousOn (fun u:FlatLocal25=>v (y+u)) (closedBall 0 r):=
    hv.comp (continuous_const.add continuous_id).continuousOn hmap
  obtain ⟨ε,hε,hεr,b,hb,hbo,hbl,hbz⟩:=transverse_zero_linearization_on
    (fun u=>v (y+u)) L r hr hvc h0 hder
  let g:FlatLocal25→FlatLocal25:=fun z=>b (z-y)
  have hg:ContinuousOn g (closedBall y r):=hb.comp (continuous_id.sub continuous_const).continuousOn (by
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz ⊢
    simpa only [sub_zero] using hz)
  have hgb (z:FlatLocal25) (hz:r≤‖z-y‖):g z=v z:=by
    rw [show g z=b (z-y) from rfl,hbo _ (hεr.le.trans hz),show y+(z-y)=z by abel]
  have hgz (z:FlatLocal25) (hz: z∈closedBall y r):g z=0↔z=y:=by
    by_cases h:‖z-y‖≤ε
    · change b (z-y)=0↔z=y
      rw [hbz _ h,sub_eq_zero]
    · change b (z-y)=0↔z=y
      rw [hbo _ (le_of_not_ge h),show y+(z-y)=z by abel]
      exact hV z hz
  have hgLin (z:FlatLocal25) (hz:‖z-y‖≤ε/2):g z=L (z-y):=hbl _ hz
  have hm : MapsTo ψ T (closedBall y r) := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rwa [hleft z hz]
  have hright : ∀ R∈T,P (ψ R)=R := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rw [hleft z hz]
  let p : FlatActualUnionPoint→FlatLocal25×FlatLocal25 := fun R=>(ψ R,g (ψ R))
  let u : FlatActualUnionPoint→E32 := decode ∘ p
  have hu : ContinuousOn u T := hd.comp (hψ.prodMk (hg.comp hψ hm)) (fun R hR=>hm hR)
  have hfront : EqOn u w (frontier T) := by
    intro R hR
    have hRT : R∈T := by
      have h := frontier_subset_closure hR
      rwa [hclosed.closure_eq] at h
    change decode (ψ R,g (ψ R))=w R
    rw [hgb _ (hboundary R hR).symm.le,he _ (hm hRT),hright R hRT]
  let w' := T.piecewise u w
  have hw' : Continuous w' := by
    rw [←continuousOn_univ]
    apply ContinuousOn.piecewise
    · intro R hR; exact hfront hR.2
    · rw [hclosed.closure_eq]
      exact hu.mono inter_subset_right
    · exact hw.continuousOn
  refine ⟨w',hw',?_,?_,?_,?_,?_⟩
  · intro R
    by_cases hR:R∈T
    · rw [show w' R=u R from piecewise_eq_of_mem T u w hR]
      change matVec33 R.val (decode (ψ R,g (ψ R)))=0
      exact (congrArg (fun Q:FlatActualUnionPoint =>
        matVec33 Q.val (decode (ψ R,g (ψ R)))) (hright R hR).symm).trans
        (hdp _ (hm hR) _)
    · simpa [w',piecewise_eq_of_notMem T u w hR] using hperp R
  · intro R hR
    have hn:R∉T := fun h=>hdrop R h hR
    rw [show w' R=w R from piecewise_eq_of_notMem T u w hn]
    exact hD R hR
  · intro R hR
    exact piecewise_eq_of_notMem T u w hR
  · intro R hR
    rw [show w' R=u R from piecewise_eq_of_mem T u w hR]
    change decode (ψ R,g (ψ R))=0↔R=P y
    rw [hdz _ (hm hR),hgz _ (hm hR)]
    constructor
    · intro h; rw [←hright R hR,h]
    · rintro rfl
      exact hleft y (by rw [mem_closedBall]; simp [hr.le])
  · refine ⟨ε/2,by positivity,?_⟩
    intro z hz
    have hzball:z∈closedBall y r:=by
      rw [mem_closedBall,dist_eq_norm]
      exact hz.trans (by linarith)
    have hzT:P z∈T:=by rw [hT]; exact ⟨z,hzball,rfl⟩
    rw [show w' (P z)=u (P z) from piecewise_eq_of_mem T u w hzT]
    change decode (ψ (P z),g (ψ (P z)))=decode (z,L (z-y))
    rw [hleft z hzball,hgLin z hz]

#print axioms linearize_actual_union_flat_patch
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BActualChartedSeamLoop
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The two actual centered relative chart ranges are distinguished, so
a traversed path cannot silently switch charts between the two overlaps. -/
def bCenteredFiniteChart : Set Mat33 :=
  {P|P∈bPhysicalExclusiveOrdinary ∧ bProjectorCenter P=0 ∧ finiteInverseGuard P}
def bCenteredSeamChart : Set Mat33 :=
  {P|P∈bPhysicalExclusiveOrdinary ∧ bProjectorCenter P=0 ∧ seamInverseGuard P}

theorem bCenteredFiniteChart_regular : bCenteredFiniteChart⊆bCenteredRegularReturn :=
  fun _ h=>⟨h.1,h.2.1,Or.inl h.2.2⟩
theorem bCenteredSeamChart_regular : bCenteredSeamChart⊆bCenteredRegularReturn :=
  fun _ h=>⟨h.1,h.2.1,Or.inr h.2.2⟩

theorem bFixedPrefix_finiteChart (p:PrefixParams) (hD:p.D0_drop≠0):
    bFixedPrefixPhysicalRetained p⊆bCenteredFiniteChart := by
  intro P hP
  have hEx:=bFixedPrefix_avoids_competing p hD hP
  obtain ⟨z,hz,rfl⟩:=hP
  obtain ⟨h0,hp,hK,hWY⟩:=bFixedPrefix_guards p hD z hz
  let n:=bFixedPrefixParams p z
  have hd:(centeredPrefixOfNorm n).D0_drop≠0:=by rw [hp];exact hD
  have hK':K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0:=by rw [hp];exact hK
  have hWY':genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n:=by rw [hp];exact hWY
  change normProj25 .product20 n∈bCenteredFiniteChart
  refine ⟨hEx,?_,finiteInverseGuard_actual n h0 hd hK' hWY'⟩
  rw [bProjectorCenter_actual,bCentered_shift_zero n h0]

theorem bRegular_actual_seam_arcs_charted (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x:ℝ) (v:Fin 3→ℝ) (hv:v≠0) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p):
    ∃ r>0,
      JoinedIn bCenteredSeamChart
        (genSeamProj p ρ s x (-r) v u w) (genSeamProj p ρ s x r v u w) ∧
      JoinedIn (bFixedPrefixPhysicalRetained p)
        (genSeamProj p ρ s x r v u w) (genSeamProj p ρ s x (-r) v u w) := by
  have hcenter:=seamInverseGuard_actual_zero p hD ρ s x v hv hguard u w
  have hc:Continuous (fun t:ℝ=>genSeamProj p ρ s x t v u w):=
    continuous_genSeamProj_time p ρ s x v u w
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),seamInverseGuard (genSeamProj p ρ s x t v u w):=
    hc.continuousAt.tendsto.eventually (seamInverseGuard_eventually hcenter)
  obtain ⟨δ,hδ,hδall⟩:=Metric.mem_nhds_iff.mp hnear
  obtain ⟨r,hr,hrδ,hreturn⟩:=genSeam_two_sides_same_finite_component_small p hD ρ s x v hv u w hδ
  refine ⟨r,hr,?_,hreturn.symm⟩
  let f:ℝ→Mat33:=fun a=>genSeamProj p ρ s x (-r+2*r*a) v u w
  have hf:Continuous f:=hc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have h0:f 0=genSeamProj p ρ s x (-r) v u w:=by simp [f]
  have h1:f 1=genSeamProj p ρ s x r v u w:=by unfold f;congr 1;ring
  exact JoinedIn.ofLine hf.continuousOn h0 h1 (by
    rintro P ⟨a,ha,rfl⟩
    let t:ℝ:=-r+2*r*a
    have hball:t∈Metric.ball (0:ℝ) δ:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      have hl:=mul_nonneg hr.le ha.1
      have hu:=mul_le_mul_of_nonneg_left ha.2 hr.le
      dsimp [t]
      constructor <;> linarith
    change genSeamProj p ρ s x t v u w∈bCenteredSeamChart
    exact ⟨genSeam_actualArc_exclusive p hD ρ s x v hv u w hguard t,
      (genSeam_prefix_readout p hD ρ s x t v u w).1,hδall hball⟩)


/-- Exact two chart path cover: after centering the entire forward
segment stays in the single actual seam chart, and the entire return
stays in the single actual finite chart. No abstract open-cover axiom. -/
theorem bGenericIncident_charted_return (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (normProj25 .product20 u) p=p) :
    ∃ t:ℝ,∃ q:PrefixParams,∃ r>0,
      let v:Fin 3→ℝ:=![0,0,1]
      let C0:=genSeamProj q 0 0 0 (-r) v 0 0
      let C1:=genSeamProj q 0 0 0 r v 0 0
      let P0:=affineSpaceProj (-t) C0
      q.D0_drop≠0 ∧
      JoinedIn bFullRegularReturn (normProj25 .product20 u) P0 ∧
      JoinedIn bCenteredSeamChart C0 C1 ∧ JoinedIn bCenteredFiniteChart C1 C0 := by
  obtain ⟨t,q,a,ha,hD,hreach,_,_⟩:=bGenericIncident_regular_return u hi hfix
  let v:Fin 3→ℝ:=![0,0,1]
  have hv:v≠0:=by intro h;have hh:=congrFun h 2;norm_num [v] at hh
  have hgv:polyOf3 v*L0_drop q∉V2_sub q:=by
    rw [show polyOf3 v=(X:ℝ[X])^3 from by simp [polyOf3,v]]
    exact X3_mul_L0_not_mem_V2 q hD
  obtain ⟨r,hr,hf,hreturn⟩:=bRegular_actual_seam_arcs_charted q hD 0 0 0 v hv 0 0 hgv
  have hτ:(-a:ℝ)≠0:=neg_ne_zero.mpr ha.ne'
  have hW:(0:Fin 4→ℝ) 2≠1/(-a):=Ne.symm (one_div_ne_zero hτ)
  have hmem:=genSeamProj_finite_retained q hD 0 0 0 (-a) hτ v hv 0 0 hW
  have hlink := (bFixedPrefixPhysicalRetained_pathConnected q).joinedIn _ hmem _ hreturn.target_mem
  have hlink' := bCenteredRegularReturn_shift_joined (-t) (hlink.mono (bFixedPrefix_regular q hD))
  exact ⟨t,q,r,hr,hD,hreach.trans hlink',hf,hreturn.mono (bFixedPrefix_finiteChart q hD)⟩

#print axioms bGenericIncident_charted_return
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BGenericActualReversingLoop
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section

/-- The exact original loop endpoints in the full transition coordinate
ordering, including their actual free center. -/
def bLoopTransPack (t:ℝ) (p:PrefixParams) (τ:ℝ) : SeamTransitionSpace
  | .inl (.inl i) => (![t,p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3,0,0,0,0,0,0,0]:Fin 16→ℝ) i
  | .inl (.inr i) => (![τ,0,0,1]:Fin 4→ℝ) i
  | .inr _ => 0

theorem bLoopTransPack_prefix (t:ℝ) (p:PrefixParams) (τ:ℝ) :
    seam24Prefix (transEarlier (bLoopTransPack t p τ))=p := by
  change prefixCoords ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]=p
  cases p; rfl

theorem bLoopTransPack_tau (t:ℝ) (p:PrefixParams) (τ:ℝ) :
    transC (bLoopTransPack t p τ) 0=τ := rfl

theorem bLoopTransPack_physical (t:ℝ) (p:PrefixParams) (τ:ℝ) :
    seamTransitionPhysical (bLoopTransPack t p τ)=
      affineSpaceProj (-t) (genSeamProj p 0 0 0 τ ![0,0,1] 0 0) := by
  unfold seamTransitionPhysical
  rw [bLoopTransPack_prefix]
  rfl

/-- Actual reversing B loop for every original generic physical incident
point. The two transition signs are signs of its full Fréchet derivative,
and the two charts represent precisely the same physical projectors. -/
theorem bGenericIncident_actual_reversing_loop (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (normProj25 .product20 u) p=p) :
    ∃ t:ℝ,∃ q:PrefixParams,∃ r>0,
      let A:=bLoopTransPack t q (-r)
      let B:=bLoopTransPack t q r
      let P0:=seamTransitionPhysical A
      let P1:=seamTransitionPhysical B
      q.D0_drop≠0 ∧
      JoinedIn bFullRegularReturn (normProj25 .product20 u) P0 ∧
      JoinedIn (affineSpaceProj (-t) '' bCenteredSeamChart) P0 P1 ∧
      JoinedIn (affineSpaceProj (-t) '' bCenteredFiniteChart) P1 P0 ∧
      finiteTransitionPhysical (actualSeamTransition A)=P0 ∧
      finiteTransitionPhysical (actualSeamTransition B)=P1 ∧
      0<(actualSeamFrechetMatrix A).det ∧ (actualSeamFrechetMatrix B).det<0 := by
  obtain ⟨t,q,r,hr,hD,hreach,hforward,hreturn⟩:=bGenericIncident_charted_return u hi hfix
  have hs:ContinuousOn (affineSpaceProj (-t)) bCenteredSeamChart :=
    (affineSpaceProj_continuousOn (-t) (shapePiv8 .product20)).mono
      (fun R hR=>⟨OmegaB_subset_Gr8 hR.1.1.1,hR.1.1.2⟩)
  have hf:ContinuousOn (affineSpaceProj (-t)) bCenteredFiniteChart :=
    (affineSpaceProj_continuousOn (-t) (shapePiv8 .product20)).mono
      (fun R hR=>⟨OmegaB_subset_Gr8 hR.1.1.1,hR.1.1.2⟩)
  have hforward' := hforward.map hs
  have hreturn' := hreturn.map hf
  let A:=bLoopTransPack t q (-r)
  let B:=bLoopTransPack t q r
  have hDA:(seam24Prefix (transEarlier A)).D0_drop≠0:=by rw [bLoopTransPack_prefix];exact hD
  have hDB:(seam24Prefix (transEarlier B)).D0_drop≠0:=by rw [bLoopTransPack_prefix];exact hD
  have hτA:transC A 0≠0:=by rw [bLoopTransPack_tau];exact neg_ne_zero.mpr hr.ne'
  have hτB:transC B 0≠0:=by rw [bLoopTransPack_tau];exact hr.ne'
  refine ⟨t,q,r,hr,hD,?_,?_,?_,
    actualSeamTransition_physical_eq A hDA hτA,actualSeamTransition_physical_eq B hDB hτB,?_,?_⟩
  · rw [bLoopTransPack_physical];exact hreach
  · rw [bLoopTransPack_physical,bLoopTransPack_physical];exact hforward'
  · rw [bLoopTransPack_physical,bLoopTransPack_physical];exact hreturn'
  · change 0<(actualSeamFrechetMatrix A).det
    rw [actualSeamFrechet_orientation A hDA hτA,bLoopTransPack_tau,neg_neg]
    exact hr
  · change (actualSeamFrechetMatrix B).det<0
    rw [actualSeamFrechet_orientation B hDB hτB,bLoopTransPack_tau]
    exact neg_lt_zero.mpr hr

#print axioms bGenericIncident_actual_reversing_loop
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BActualLoopLiteralCoords
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 250000
theorem bLoopTransPack_seam_coords (t:ℝ) (p:PrefixParams) (τ:ℝ):
    (transSeamEquiv (bLoopTransPack t p τ)).2=
      seamPack ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] 0 0 0 τ ![0,0,1] 0 0 := by
  let z:=bLoopTransPack t p τ
  have hp:transPrefix z=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]:=by
    funext i;fin_cases i <;> rfl
  have hv:transV z=![0,0,1]:=by funext i;fin_cases i <;> rfl
  have hu:transU z=0:=by funext i;rfl
  have hw:transW z=0:=by funext i;fin_cases i <;> rfl
  change seamPack (transPrefix z) (transR z 9) (transR z 10) (transR z 11)
    (transC z 0) (transV z) (transU z) (transW z)=_
  rw [hp,hv,hu,hw]; rfl
#print axioms bLoopTransPack_seam_coords
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BSeamActualDerivativeEquiv
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- The derivative of the original physical seam transition, not a formal
coefficient Jacobian, is a genuine invertible real linear map. -/
theorem actualSeamDerivative_equiv (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0):
    ∃ T:SeamTransitionSpace≃L[ℝ] SeamTransitionSpace,
      HasFDerivAt actualSeamTransition T.toContinuousLinearMap z ∧
      LinearMap.det T.toLinearEquiv.toLinearMap= -transC z 0 := by
  let A:=fderiv ℝ actualSeamTransition z
  have hA:HasFDerivAt actualSeamTransition A z:=
    ((actualSeamTransition_smoothAt z hD hτ).differentiableAt (by norm_num)).hasFDerivAt
  let b:=Pi.basisFun ℝ SeamTransitionIndex
  have hM:LinearMap.toMatrix b b A.toLinearMap=actualSeamFrechetMatrix z:=by
    ext i j
    simp [b,actualSeamFrechetMatrix,A]
  have hdet:(LinearMap.toMatrix b b A.toLinearMap).det= -transC z 0:=by
    rw [hM,actualSeamFrechet_orientation z hD hτ]
  have hn:IsUnit (LinearMap.toMatrix b b A.toLinearMap).det:=by
    rw [hdet];exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hτ)
  let T:SeamTransitionSpace≃L[ℝ] SeamTransitionSpace:=
    (LinearEquiv.ofIsUnitDet hn).toContinuousLinearEquiv
  have hT:T.toContinuousLinearMap=A:=by
    ext i j
    rfl
  refine ⟨T,hT.symm ▸ hA,?_⟩
  change LinearMap.det T.toContinuousLinearMap.toLinearMap=_
  rw [hT,←LinearMap.det_toMatrix b,hdet]

/-- In one common fixed real coordinate basis the genuine local displacement
map still has determinant -τ. Both actual chart orderings use the same e. -/
theorem actualSeamDerivative_displacement (e:SeamTransitionSpace≃L[ℝ] (Fin 25→ℝ))
    (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0):
    ∃ T:(Fin 25→ℝ)≃L[ℝ] (Fin 25→ℝ),
      HasFDerivAt (fun u=>e (actualSeamTransition (z+e.symm u)-actualSeamTransition z))
        T.toContinuousLinearMap 0 ∧ LinearMap.det T.toLinearEquiv.toLinearMap= -transC z 0 := by
  obtain ⟨D,hD',hdet⟩:=actualSeamDerivative_equiv z hD hτ
  let T:=e.symm.trans (D.trans e)
  have hx:HasFDerivAt (fun u:(Fin 25→ℝ)=>z+e.symm u) e.symm.toContinuousLinearMap 0:=
    e.symm.toContinuousLinearMap.hasFDerivAt.const_add z
  have hx0:z+e.symm (0:(Fin 25→ℝ))=z:=by simp
  have hD'' : HasFDerivAt actualSeamTransition D.toContinuousLinearMap (z+e.symm (0:(Fin 25→ℝ))) :=
    hx0.symm ▸ hD'
  have h' := hD''.comp 0 hx
  have hh:=h'.sub_const (actualSeamTransition z)
  have h := e.toContinuousLinearMap.hasFDerivAt.comp 0 hh
  have hT:T.toContinuousLinearMap=e.toContinuousLinearMap.comp
      (D.toContinuousLinearMap.comp e.symm.toContinuousLinearMap):=by
    ext u i
    rfl
  have hTlin:T.toLinearEquiv.toLinearMap =
      (e.toLinearEquiv : SeamTransitionSpace→ₗ[ℝ](Fin 25→ℝ)) ∘ₗ D.toLinearEquiv.toLinearMap ∘ₗ
      (e.toLinearEquiv.symm : (Fin 25→ℝ)→ₗ[ℝ] SeamTransitionSpace):=by
    ext u i
    rfl
  refine ⟨T,?_,?_⟩
  · rw [hT]
    exact h
  · rw [hTlin]
    exact (LinearMap.det_conj D.toLinearEquiv.toLinearMap e.toLinearEquiv).trans hdet

#print axioms actualSeamDerivative_equiv
#print axioms actualSeamDerivative_displacement
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source BSeamActualStrictDisplacement
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

/-- In one common fixed real coordinate basis the genuine local displacement
map still has determinant -τ. Both actual chart orderings use the same e. -/
theorem actualSeamDerivative_strict_displacement (e:SeamTransitionSpace≃L[ℝ] (Fin 25→ℝ))
    (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0):
    ∃ T:(Fin 25→ℝ)≃L[ℝ] (Fin 25→ℝ),
      HasStrictFDerivAt (fun u=>e (actualSeamTransition (z+e.symm u)-actualSeamTransition z))
        T.toContinuousLinearMap 0 ∧ LinearMap.det T.toLinearEquiv.toLinearMap= -transC z 0 := by
  obtain ⟨D,hD0,hdet⟩:=actualSeamDerivative_equiv z hD hτ
  have hD':HasStrictFDerivAt actualSeamTransition D.toContinuousLinearMap z:=
    (actualSeamTransition_smoothAt z hD hτ).hasStrictFDerivAt hD0 (by norm_num)
  let T:=e.symm.trans (D.trans e)
  have hx:HasStrictFDerivAt (fun u:(Fin 25→ℝ)=>z+e.symm u) e.symm.toContinuousLinearMap 0:=
    e.symm.toContinuousLinearMap.hasStrictFDerivAt.const_add z
  have hx0:z+e.symm (0:(Fin 25→ℝ))=z:=by simp
  have hD'' : HasStrictFDerivAt actualSeamTransition D.toContinuousLinearMap (z+e.symm (0:(Fin 25→ℝ))) :=
    hx0.symm ▸ hD'
  have h' := hD''.comp 0 hx
  have hh:=h'.sub_const (actualSeamTransition z)
  have h := e.toContinuousLinearMap.hasStrictFDerivAt.comp 0 hh
  have hT:T.toContinuousLinearMap=e.toContinuousLinearMap.comp
      (D.toContinuousLinearMap.comp e.symm.toContinuousLinearMap):=by
    ext u i
    rfl
  have hTlin:T.toLinearEquiv.toLinearMap =
      (e.toLinearEquiv : SeamTransitionSpace→ₗ[ℝ](Fin 25→ℝ)) ∘ₗ D.toLinearEquiv.toLinearMap ∘ₗ
      (e.toLinearEquiv.symm : (Fin 25→ℝ)→ₗ[ℝ] SeamTransitionSpace):=by
    ext u i
    rfl
  refine ⟨T,?_,?_⟩
  · rw [hT]
    exact h
  · rw [hTlin]
    exact (LinearMap.det_conj D.toLinearEquiv.toLinearMap e.toLinearEquiv).trans hdet

#print axioms actualSeamDerivative_strict_displacement
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source DipoleActualAxisDirection
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Metric Topology Filter
noncomputable section
variable {ι:Type*}

/-- The exact scalar axial profile is |t|−1. It has the same sign as
t²−1 and is exactly affine near each root. -/
def dipoleAxisScalar (t:ℝ):ℝ:=|t|-1

theorem continuous_dipoleAxisScalar:Continuous dipoleAxisScalar:=continuous_abs.sub continuous_const

theorem dipoleAxisScalar_zero (t:ℝ):dipoleAxisScalar t=0↔t=(-1:ℝ)∨t=1:=by
  unfold dipoleAxisScalar
  rw [sub_eq_zero,abs_eq (by norm_num : (0:ℝ)≤1)]
  tauto

/-- The original axial section becomes a genuinely continuous nonzero
direction after dividing by the scalar profile, including at both
transverse zeros. Near each germ the direction is exactly constant. -/
theorem dipole_axis_direction
    (v:ℝ→ι→ℝ) (hv:Continuous v) (uLeft uRight:ι→ℝ)
    (huLeft:uLeft≠0) (huRight:uRight≠0)
    {η:ℝ} (hη:0<η) (hη1:η<1)
    (hleft:∀ t:ℝ,|t+1|≤η→v t=(-(t+1)) • uLeft)
    (hright:∀ t:ℝ,|t-1|≤η→v t=(t-1) • uRight)
    (hn:∀ t:ℝ,|t|≤2→t≠(-1:ℝ)→t≠1→v t≠0):
    ∃ u:ℝ→ι→ℝ,Continuous u ∧
      (∀ t:ℝ,v t=dipoleAxisScalar t • u t) ∧
      (∀ t:ℝ,|t|≤2→u t≠0) ∧
      (∀ t:ℝ,|t+1|≤η→u t=uLeft) ∧
      (∀ t:ℝ,|t-1|≤η→u t=uRight) := by
  classical
  let u:ℝ→ι→ℝ:=fun t=>if t=(-1:ℝ) then uLeft else if t=1 then uRight else (dipoleAxisScalar t)⁻¹ • v t
  have hl (t:ℝ) (ht:|t+1|≤η):u t=uLeft:=by
    have hh:=abs_le.mp ht
    have hneg:t<0:=by linarith
    by_cases he:t=(-1:ℝ)
    · simp [u,he]
    · have hn1:t≠1:=by linarith
      have hsc:dipoleAxisScalar t=-(t+1):=by
        unfold dipoleAxisScalar
        rw [abs_of_neg hneg];ring
      have hsc0:dipoleAxisScalar t≠0:=fun h=>(dipoleAxisScalar_zero t).mp h |>.elim he hn1
      simp only [u,ite_eq_right he,ite_eq_right hn1,hleft t ht,←hsc,smul_smul,
        inv_mul_cancel₀ hsc0,one_smul]
  have hr (t:ℝ) (ht:|t-1|≤η):u t=uRight:=by
    have hh:=abs_le.mp ht
    have hpos:0<t:=by linarith
    have hn0:t≠(-1:ℝ):=by linarith
    by_cases he:t=1
    · simp only [u,ite_eq_right hn0,ite_eq_left he]
    · have hsc:dipoleAxisScalar t=t-1:=by unfold dipoleAxisScalar;rw [abs_of_pos hpos]
      have hsc0:dipoleAxisScalar t≠0:=fun h=>(dipoleAxisScalar_zero t).mp h |>.elim hn0 he
      simp only [u,ite_eq_right hn0,ite_eq_right he,hright t ht,←hsc,smul_smul,
        inv_mul_cancel₀ hsc0,one_smul]
  have hu:Continuous u:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases hL:t=(-1:ℝ)
    · subst t
      have hball:ball (-1:ℝ) η∈𝓝 (-1:ℝ):=Metric.ball_mem_nhds _ hη
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [hball] with z hz
      exact hl z (by rw [mem_ball,Real.dist_eq,sub_neg_eq_add] at hz;exact hz.le)
    · by_cases hR:t=1
      · subst t
        have hball:ball (1:ℝ) η∈𝓝 (1:ℝ):=Metric.ball_mem_nhds _ hη
        apply continuousAt_const.congr_of_eventuallyEq
        filter_upwards [hball] with z hz
        exact hr z (by rw [mem_ball,Real.dist_eq] at hz;exact hz.le)
      · have hsc:dipoleAxisScalar t≠0:=fun h=>(dipoleAxisScalar_zero t).mp h |>.elim hL hR
        have hc:(ContinuousAt (fun z:ℝ=>(dipoleAxisScalar z)⁻¹ • v z) t):=
          (continuous_dipoleAxisScalar.continuousAt.inv₀ hsc).smul hv.continuousAt
        apply hc.congr_of_eventuallyEq
        filter_upwards [continuous_id.continuousAt.eventually_ne hL,
          continuous_id.continuousAt.eventually_ne hR] with z hzL hzR
        change z≠(-1:ℝ) at hzL
        change z≠(1:ℝ) at hzR
        simp only [u,ite_eq_right hzL,ite_eq_right hzR]
  have he (t:ℝ):v t=dipoleAxisScalar t • u t:=by
    by_cases hL:t=(-1:ℝ)
    · subst t
      have hv0:=hleft (-1) (by simp [hη.le])
      simp [dipoleAxisScalar,hv0]
    · by_cases hR:t=1
      · subst t
        have hv0:=hright 1 (by simp [hη.le])
        simp [dipoleAxisScalar,hv0]
      · have hsc:dipoleAxisScalar t≠0:=fun h=>(dipoleAxisScalar_zero t).mp h |>.elim hL hR
        simp [u,hL,hR,smul_smul,mul_inv_cancel₀ hsc]
  refine ⟨u,hu,he,?_,hl,hr⟩
  intro t ht
  by_cases hL:t=(-1:ℝ)
  · subst t
    rw [hl _ (by simp [hη.le])]
    exact huLeft
  · by_cases hR:t=1
    · subst t
      rw [hr _ (by simp [hη.le])]
      exact huRight
    · intro hzero
      apply hn t ht hL hR
      rw [he,hzero,smul_zero]

#print axioms dipole_axis_direction
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
