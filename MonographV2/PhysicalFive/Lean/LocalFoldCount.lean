import QuadraticRealSheet
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Filter Topology
noncomputable section
def invPair (p:Q):Q:=((p.1-Real.sqrt (p.1^2-4*p.2))/2,(p.1+Real.sqrt (p.1^2-4*p.2))/2)
def OrderedLift (p xy:Q):Prop:=xy.1<xy.2 ∧ xy.1+xy.2=p.1 ∧ xy.1*xy.2=p.2
theorem recover_pair (p xy:Q) (h:OrderedLift p xy):xy=invPair p:=by
 obtain ⟨lt,s,m⟩:=h
 have e:p.1^2-4*p.2=(xy.2-xy.1)^2:=by rw [←s,←m];ring
 have g:=Real.sqrt_sq (sub_nonneg.mpr lt.le)
 unfold invPair;rw [e,g,←s];apply Prod.ext <;> dsimp <;> ring
theorem first_fold_in_parameter (p:Q) (h:0<p.1^2-4*p.2):OrderedLift p (invPair p):=by
 have g:=Real.sqrt_pos.mpr h;have q:=Real.sq_sqrt h.le
 unfold OrderedLift invPair;dsimp
 refine ⟨by linarith,by ring,by nlinarith⟩
theorem real_lift_implies (p xy:Q) (h:OrderedLift p xy):0<p.1^2-4*p.2:=by
 obtain ⟨lt,s,m⟩:=h
 rw [←s,←m];nlinarith [sq_pos_of_pos (sub_pos.mpr lt)]

/-- The double-reciprocal sheet contributes exactly one sorted real pair
on the positive-discriminant side of its own two-dimensional chart, and
none on the other side. Includes both original lower rows and all nine
original secant-energy rows, not merely the scalar quadratic equation. -/
theorem physical_first_fold_count {y:ℝ} (hy:Phi y=0) (α l e:ℝ):
 ∃Y Z:ℝ→ℝ,∃L:Q→Fin 5→Q,Y 0=y ∧ Z 0=zeroArm y ∧
 (∀ V i,AnalyticAt ℝ (eng L V i) (0,0)) ∧
 ∀ᶠ p in 𝓝 ((0,0):Q),
 let f:=fun t=>upperFive α l e t (Y t) (Z t)
 let Lift:=fun xy:Q=>OrderedLift p xy ∧
   reciprocalRows xy.1 (Y xy.1) (Z xy.1)=(0,0) ∧ reciprocalRows xy.2 (Y xy.2) (Z xy.2)=(0,0) ∧
   ∀V i,eng L V i p=pairSection V f xy.1 xy.2 i
 (0<p.1^2-4*p.2 ↔ ∃!xy,Lift xy) ∧ (p.1^2-4*p.2≤0 → ¬∃xy,Lift xy) := by
 obtain ⟨Y,Z,L,ey,ez,_,_,lower,_,aa,ee⟩:=physical_real_sheet hy α l e
 refine ⟨Y,Z,L,ey,ez,aa,?_⟩
 have cc:Continuous invPair:=by unfold invPair;fun_prop
 have st:invPair (0,0)=(0,0):=by simp [invPair]
 have t:Tendsto invPair (𝓝 (0,0)) (𝓝 (0,0)):=by simpa only [st] using (cc.continuousAt (x:=((0,0):Q))).tendsto
 have left:Tendsto (fun p:Q=>(invPair p).1) (𝓝 (0,0)) (𝓝 0):=continuousAt_fst.tendsto.comp t
 have right:Tendsto (fun p:Q=>(invPair p).2) (𝓝 (0,0)) (𝓝 0):=continuousAt_snd.tendsto.comp t
 filter_upwards [t.eventually ee,left.eventually lower,right.eventually lower] with p he h1 h2
 dsimp only
 constructor
 · constructor
   · intro hd
     have ho:=first_fold_in_parameter p hd
     refine ⟨invPair p,⟨ho,h1,h2,?_⟩,fun r hr=>recover_pair p r hr.1⟩
     intro V i
     have eqn:((invPair p).1+(invPair p).2,(invPair p).1*(invPair p).2)=p:=Prod.ext ho.2.1 ho.2.2
     simpa only [eqn] using he ho.1.ne V i
   · rintro ⟨r,hr,_⟩;exact real_lift_implies p r hr.1
 · rintro hn ⟨r,hr⟩;exact (not_lt_of_ge hn) (real_lift_implies p r hr.1)
#print axioms physical_first_fold_count
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
