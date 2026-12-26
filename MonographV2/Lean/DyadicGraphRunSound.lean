import DyadicGraphLive
import SixTauGraphSemantics
namespace ChapterSixVolume
noncomputable section
variable {n K:ℕ}
set_option maxHeartbeats 4000000

/-- All supplied affine input models are valid for any common bounded
noise choice. This is discharged for the literal frozen certificate by
its rational center, linear rows, and zero H/k arrays. -/
def GraphInputs (S:ℤ) (v:Fin n→ℝ) (x:ℕ→ℝ) (inputs:Array FrozenDyadicJet) : Prop :=
  ∀ i a,inputs[i]?=some a →
    ∃ m: TaylorModel (Fin n) (Fin K),
      (a.thaw n K).Sound S m ∧ ∀ u:Fin K→ℝ,m.eval v u=x i

theorem graphStep_live {S:ℤ} (hS:0<S) {v:Fin n→ℝ} {u:Fin K→ℝ} {x target:ℕ→ℝ}
    {inputs:Array FrozenDyadicJet} {s t:GraphState} {models:ℕ→TaylorModel (Fin n) (Fin K)}
    {op:GraphOp} (hin:GraphInputs (K:=K) S v x inputs)
    (hl:GraphLive S v u target s models) (hv:∀ k,|v k|≤1) (hu:∀ k,|u k|≤1)
    (hval:target s.val.size=graphOpReal x target op)
    (hr:graphStep S n K inputs s op=some t) :
    t.val.size=s.val.size+1 ∧
      ∃ (u' : Fin K → ℝ) (models' : ℕ → TaylorModel (Fin n) (Fin K)), (∀ k,|u' k|≤1) ∧ GraphLive S v u' target t models' := by
  cases href:s.refs[s.val.size]? with
  | none=>simp [graphStep,href] at hr
  | some r=>
    by_cases hz:r=0
    · simp [graphStep,href,hz] at hr
      subst t
      exact ⟨by simp,u,models,hu,GraphLive.skip hl⟩
    · cases op with
      | input i=>
        cases hi:inputs[i]? with
        | none=>simp [graphStep,href,hz,hi] at hr
        | some a=>
          simp [graphStep,href,hz,hi] at hr
          subst t
          obtain ⟨m,hm,he⟩:=hin i a hi
          refine ⟨by simp,u,_,hu,GraphLive.push hl hm ?_⟩
          rw [he u,hval]; rfl
      | const a b=>
        by_cases hb:0<b
        · simp [graphStep,href,hz,hb] at hr
          subst t
          let c:ℝ:=(a:ℝ)/(b:ℝ)
          have hc:(FValue.scalar (DyadicIvl.ofFrac S a b)).Cert S (TaylorModel.constant c:TaylorModel (Fin n) (Fin K)):=
            ⟨c,rfl,DyadicIvl.ofFrac_holds hb⟩
          refine ⟨by simp,u,_,hu,GraphLive.push hl hc ?_⟩
          rw [TaylorModel.constant_eval,hval]; rfl
        · simp [graphStep,href,hz,hb] at hr
      | add i j=>
        cases ha:s.lookup i with
        | none=>simp [graphStep,href,hz,ha] at hr
        | some a=>
          cases hb:s.lookup j with
          | none=>simp [graphStep,href,hz,ha,hb] at hr
          | some b=>
            simp [graphStep,href,hz,ha,hb] at hr
            have hca:= (hl i a ha).1
            have hcb:= (hl j b hb).1
            refine ⟨GraphState.pushRelease_size hr,u,_,hu,
              GraphLive.pushRelease hl hr (FValue.add_cert hca hcb) ?_⟩
            rw [TaylorModel.add_eval,(hl i a ha).2,(hl j b hb).2,hval]; rfl
      | sub i j=>
        cases ha:s.lookup i with
        | none=>simp [graphStep,href,hz,ha] at hr
        | some a=>
          cases hb:s.lookup j with
          | none=>simp [graphStep,href,hz,ha,hb] at hr
          | some b=>
            simp [graphStep,href,hz,ha,hb] at hr
            have hca:= (hl i a ha).1
            have hcb:= (hl j b hb).1
            refine ⟨GraphState.pushRelease_size hr,u,_,hu,
              GraphLive.pushRelease hl hr (FValue.sub_cert hS hca hcb) ?_⟩
            rw [TaylorModel.add_eval,TaylorModel.smul_eval,(hl i a ha).2,(hl j b hb).2,hval]
            simp [graphOpReal,sub_eq_add_neg]
      | mul i j=>
        cases ha:s.lookup i with
        | none=>simp [graphStep,href,hz,ha] at hr
        | some a=>
          cases hb:s.lookup j with
          | none=>simp [graphStep,href,hz,ha,hb] at hr
          | some b=>
            cases a with
            | scalar a=>
              cases b with
              | scalar b=>
                simp [graphStep,href,hz,ha,hb] at hr
                obtain ⟨r,t',hmi,hmj,hc⟩:=FValue.mul_scalar_scalar_cert hS (hl i _ ha).1 (hl j _ hb).1
                have hi: r=target i := by simpa [hmi] using (hl i _ ha).2
                have hj: t'=target j := by simpa [hmj] using (hl j _ hb).2
                refine ⟨GraphState.pushRelease_size hr,u,_,hu,GraphLive.pushRelease hl hr hc ?_⟩
                rw [TaylorModel.constant_eval,hi,hj,hval]; rfl
              | jet b=>
                simp [graphStep,href,hz,ha,hb] at hr
                obtain ⟨r,hmi,hc⟩:=FValue.mul_scalar_jet_cert hS (hl i _ ha).1 (hl j _ hb).1
                have hi:r=target i := by simpa [hmi] using (hl i _ ha).2
                refine ⟨GraphState.pushRelease_size hr,u,_,hu,GraphLive.pushRelease hl hr hc ?_⟩
                rw [TaylorModel.smul_eval,hi,(hl j _ hb).2,hval]; rfl
            | jet a=>
              cases b with
              | scalar b=>
                simp [graphStep,href,hz,ha,hb] at hr
                obtain ⟨r,hmj,hc⟩:=FValue.mul_scalar_jet_cert hS (hl j _ hb).1 (hl i _ ha).1
                have hj:r=target j := by simpa [hmj] using (hl j _ hb).2
                refine ⟨GraphState.pushRelease_size hr,u,_,hu,GraphLive.pushRelease hl hr hc ?_⟩
                rw [TaylorModel.smul_eval,hj,(hl i _ ha).2,hval]
                exact mul_comm _ _
              | jet b=>
                by_cases hf:s.fresh<K
                · let f:Fin K:=⟨s.fresh,hf⟩
                  simp [graphStep,href,hz,ha,hb,hf] at hr
                  have hzero:s.freshZero f=true:=by
                    unfold GraphState.freshZero
                    apply Array.all_eq_true.mpr
                    intro l hl
                    have hh:=hr.1 l hl
                    cases he:s.val[l] with
                    | none=>rfl
                    | some w=>
                      cases w with
                      | scalar a=>rfl
                      | jet z=>
                        change (match z.k[s.fresh]? with
                          | some t=>t.lo==0 && t.hi==0
                          | none=>false)=true
                        cases hk:z.k[s.fresh]? with
                        | none=>simp [he,hk] at hh
                        | some t=>simpa [he,hk] using hh
                  have hstep:({s with fresh:=s.fresh+1}:GraphState).pushRelease (.jet (a.mulAt b S n K f)) i j=some t := hr.2
                  refine ⟨by simpa using GraphState.pushRelease_size hstep,?_⟩
                  exact GraphLive.mulJet hS hl hv hu hzero ha hb hval hstep
                · simp [graphStep,href,hz,ha,hb,hf] at hr

theorem graphFold_live {S:ℤ} (hS:0<S) {v:Fin n→ℝ} {x target:ℕ→ℝ}
    {inputs:Array FrozenDyadicJet} (hin:GraphInputs (K:=K) S v x inputs)
    (hv:∀ k,|v k|≤1) (ops:List GraphOp) :
    ∀ {s t:GraphState} {u:Fin K→ℝ} {models:ℕ→TaylorModel (Fin n) (Fin K)},
      (∀ k,|u k|≤1) → GraphLive S v u target s models →
      (∀ k op,ops[k]?=some op→target (s.val.size+k)=graphOpReal x target op) →
      ops.foldlM (graphStep S n K inputs) s=some t →
      ∃ (u' : Fin K → ℝ) (models' : ℕ → TaylorModel (Fin n) (Fin K)), (∀ k,|u' k|≤1) ∧ GraphLive S v u' target t models' := by
  induction ops with
  | nil=>
    intro s t u models hu hl _ hr
    simp at hr; subst t
    exact ⟨u,models,hu,hl⟩
  | cons a ops ih=>
    intro s t u models hu hl hval hr
    cases he:graphStep S n K inputs s a with
    | none=>simp [List.foldlM,he] at hr
    | some q=>
      simp [List.foldlM,he] at hr
      have ha:target s.val.size=graphOpReal x target a:=by
        simpa using hval 0 a (by simp)
      obtain ⟨hs,u',models',hu',hl'⟩:=graphStep_live hS hin hl hv hu ha he
      apply ih hu' hl' ?_ hr
      intro k op hk
      rw [hs,Nat.add_assoc,Nat.add_comm 1 k]
      exact hval (k+1) op (by simpa using hk)

theorem runGraph_live {S:ℤ} (hS:0<S) {v:Fin n→ℝ} {x target:ℕ→ℝ}
    {inputs:Array FrozenDyadicJet} {ops:Array GraphOp} {refs:Array ℕ} {t:GraphState}
    (hin:GraphInputs (K:=K) S v x inputs) (hv:∀ k,|v k|≤1)
    (hreal:GraphRealizes ops x target) (hr:runGraph S n K inputs ops refs=some t) :
    ∃ (u' : Fin K → ℝ) (models' : ℕ → TaylorModel (Fin n) (Fin K)), (∀ k,|u' k|≤1) ∧ GraphLive S v u' target t models' := by
  unfold runGraph at hr
  rw [←Array.foldlM_toList] at hr
  apply graphFold_live hS hin hv ops.toList (s:=⟨#[],refs,0⟩)
    (u:=fun _=>0) (models:=fun _=>TaylorModel.constant 0)
  · simp
  · intro i w hi; simp [GraphState.lookup] at hi
  · intro i op hi
    simp only [Array.getElem?_toList] at hi
    simpa using hreal i op hi
  · exact hr

#print axioms graphStep_live
#print axioms runGraph_live
end
end ChapterSixVolume
