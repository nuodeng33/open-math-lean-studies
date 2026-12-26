import DyadicGraphSoundCore
namespace ChapterSixVolume
noncomputable section
variable {n K:ℕ}

def GraphLive (S:ℤ) (v:Fin n→ℝ) (u:Fin K→ℝ) (target:ℕ→ℝ)
    (s:GraphState) (models:ℕ→TaylorModel (Fin n) (Fin K)):Prop :=
  ∀ i w,s.lookup i=some w → w.Cert S (models i) ∧ (models i).eval v u=target i

theorem GraphState.lookup_lt {s:GraphState} {i:ℕ} {w:FValue}
    (h:s.lookup i=some w) : i<s.val.size :=
  (Array.getElem?_eq_some_iff.mp (GraphState.lookup_eq_some_iff.mp h)).choose

theorem GraphLive.pushRelease {S:ℤ} {v:Fin n→ℝ} {u:Fin K→ℝ} {target:ℕ→ℝ}
    {s t:GraphState} {models:ℕ→TaylorModel (Fin n) (Fin K)} {w:FValue} {m: TaylorModel (Fin n) (Fin K)} {i j:ℕ}
    (hl:GraphLive S v u target s models) (hr:s.pushRelease w i j=some t)
    (hc:w.Cert S m) (he:m.eval v u=target s.val.size) :
    GraphLive S v u target t (Function.update models s.val.size m) := by
  intro k z hk
  rcases GraphState.pushRelease_lookup hr hk with ⟨hki,rfl⟩|ho
  · subst k; simpa using And.intro hc he
  · have hn:k≠s.val.size := (GraphState.lookup_lt ho).ne
    simpa [Function.update_of_ne hn] using hl k z ho

theorem GraphLive.push {S:ℤ} {v:Fin n→ℝ} {u:Fin K→ℝ} {target:ℕ→ℝ}
    {s:GraphState} {models:ℕ→TaylorModel (Fin n) (Fin K)} {w:FValue} {m: TaylorModel (Fin n) (Fin K)}
    (hl:GraphLive S v u target s models) (hc:w.Cert S m) (he:m.eval v u=target s.val.size) :
    GraphLive S v u target {s with val:=s.val.push (some w)} (Function.update models s.val.size m) := by
  intro k z hk
  rw [GraphState.lookup_eq_some_iff] at hk
  change (s.val.push (some w))[k]?=some (some z) at hk
  rw [Array.getElem?_push] at hk
  split at hk
  · rename_i hh; subst k
    have hz:w=z:=by simpa using hk
    subst z; simpa using And.intro hc he
  · have ho:=GraphState.lookup_eq_some_iff.mpr hk
    have hn:k≠s.val.size := (GraphState.lookup_lt ho).ne
    simpa [Function.update_of_ne hn] using hl k z ho

theorem GraphLive.skip {S:ℤ} {v:Fin n→ℝ} {u:Fin K→ℝ} {target:ℕ→ℝ}
    {s:GraphState} {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (hl:GraphLive S v u target s models) :
    GraphLive S v u target {s with val:=s.val.push none} models := by
  intro k z hk
  rw [GraphState.lookup_eq_some_iff] at hk
  change (s.val.push none)[k]?=some (some z) at hk
  rw [Array.getElem?_push] at hk
  split at hk
  · simp at hk
  · exact hl k z (GraphState.lookup_eq_some_iff.mpr hk)

def GraphState.freshZero (s:GraphState) (f:Fin K) : Bool :=
  s.val.all (fun o=>match o with
    | some (.jet z) => (match z.k[f.val]? with
        | some t=>t.lo==0 && t.hi==0
        | none=>false)
    | _=>true)

theorem GraphLive.fresh_model_zero {S:ℤ} (hS:0<S) {v:Fin n→ℝ} {u:Fin K→ℝ} {target:ℕ→ℝ}
    {s:GraphState} {models:ℕ→TaylorModel (Fin n) (Fin K)} {f:Fin K}
    (hl:GraphLive S v u target s models) (hf:s.freshZero f=true) :
    ∀ i w,s.lookup i=some w → (models i).k f=0 := by
  intro i w hi
  have hc: w.Cert S (models i) := (hl i w hi).1
  cases w with
  | scalar a =>
    rcases hc with ⟨r,hr,_⟩
    simp [hr,TaylorModel.constant]
  | jet j =>
    have hil:=GraphState.lookup_lt hi
    have hv : s.val[i]'hil=some (.jet j):=
      (Array.getElem?_eq_some_iff.mp (GraphState.lookup_eq_some_iff.mp hi)).choose_spec
    unfold GraphState.freshZero at hf
    have hh:= Array.all_eq_true.mp hf i hil
    rw [hv] at hh
    cases hj:j.k[f.val]? with
    | none=>simp [hj] at hh
    | some a =>
      simp [hj] at hh
      have ha: a.Holds S ((models i).k f) := by
        have hk := hc.2.2.2 f
        simpa [FrozenDyadicJet.thaw,Array.getD_eq_getD_getElem?,hj] using hk
      exact DyadicIvl.zero_holds_eq hS hh.1 hh.2 ha

/-- The only nonlinear graph operation. All old surviving values keep
one common noise vector, and the actual rounded fresh coefficient
from the original integer graph checker bounds the defect. -/
theorem GraphLive.mulJet {S:ℤ} (hS:0<S) {v:Fin n→ℝ} {u:Fin K→ℝ} {target:ℕ→ℝ}
    {s t:GraphState} {models:ℕ→TaylorModel (Fin n) (Fin K)} {f:Fin K} {i j:ℕ}
    {a b:FrozenDyadicJet}
    (hl:GraphLive S v u target s models)
    (hv:∀ k,|v k|≤1) (hu:∀ k,|u k|≤1) (hf:s.freshZero f=true)
    (ha:s.lookup i=some (.jet a)) (hb:s.lookup j=some (.jet b))
    (hval:target s.val.size=target i*target j)
    (hr:({s with fresh:=s.fresh+1}:GraphState).pushRelease (.jet (a.mulAt b S n K f)) i j=some t) :
    ∃ (u' : Fin K → ℝ) (models' : ℕ → TaylorModel (Fin n) (Fin K)), (∀ k,|u' k|≤1) ∧ GraphLive S v u' target t models' := by
  let nodes : ℕ→TaylorModel (Fin n) (Fin K) := fun k=>
    if (s.lookup k).isSome then models k else TaylorModel.constant 0
  have hm : ∀ k w,s.lookup k=some w → nodes k=models k := by
    intro k w hk; simp [nodes,hk]
  have hn : ∀ k,(nodes k).k f=0 := by
    intro k; cases hk:s.lookup k with
    | none=>simp [nodes,hk,TaylorModel.constant]
    | some w=>rw [hm k w hk]; exact GraphLive.fresh_model_zero hS hl hf k w hk
  have hma : (a.thaw n K).Sound S (nodes i) := by rw [hm i _ ha]; exact (hl i _ ha).1
  have hmb : (b.thaw n K).Sound S (nodes j) := by rw [hm j _ hb]; exact (hl j _ hb).1
  let B := (DyadicJet.freshBound S (a.thaw n K) (b.thaw n K):ℝ)/S
  have hB := DyadicJet.freshBound_sound hS hma hmb
  obtain ⟨u',hu',hpres,he⟩:=signedGraph_mulAt_step nodes i j B f hn hB v u hv hu
  let m:=(nodes i).mulAt (nodes j) B f
  have hc:(FValue.jet (a.mulAt b S n K f)).Cert S m:=by
    change ((a.mulAt b S n K f).thaw n K).Sound S m
    rw [FrozenDyadicJet.mulAt,thaw_freeze]
    exact DyadicJet.mulAt_sound hS hma hmb f (hn i) (hn j)
  have hnew:m.eval v u'=target s.val.size:=by
    rw [show m.eval v u'=(nodes i).eval v u*(nodes j).eval v u from he,
        hm i _ ha,hm j _ hb,(hl i _ ha).2,(hl j _ hb).2,hval]
  have hold: GraphLive S v u' target {s with fresh:=s.fresh+1} models := by
    intro k w hk
    change s.lookup k=some w at hk
    refine ⟨(hl k w hk).1,?_⟩
    rw [←hm k w hk,hpres k,hm k w hk]
    exact (hl k w hk).2
  exact ⟨u',_,hu',GraphLive.pushRelease hold hr hc hnew⟩

#print axioms GraphLive.mulJet
end
end ChapterSixVolume
