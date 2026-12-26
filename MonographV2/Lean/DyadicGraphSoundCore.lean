import DyadicGraph
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000
variable {n K:ℕ}

def TaylorModel.constant (c:ℝ):TaylorModel (Fin n) (Fin K) :=
  ⟨c,fun _=>0,fun _ _=>0,fun _=>0⟩

@[simp] theorem TaylorModel.constant_eval (c:ℝ) (v:Fin n→ℝ) (u:Fin K→ℝ) :
    (TaylorModel.constant c).eval v u=c := by
  simp [TaylorModel.constant,TaylorModel.eval,TaylorModel.linear,TaylorModel.quadratic,TaylorModel.tails]

def FValue.Cert (S:ℤ) (w:FValue) (m:TaylorModel (Fin n) (Fin K)) : Prop :=
  match w with
  | .scalar c => ∃ r:ℝ,m=TaylorModel.constant r ∧ c.Holds S r
  | .jet j => (j.thaw n K).Sound S m

theorem FValue.cert_sound {S:ℤ} {w:FValue} {m:TaylorModel (Fin n) (Fin K)}
    (h:w.Cert S m) : ((w.toJet n K).thaw n K).Sound S m := by
  cases w with
  | jet j=>exact h
  | scalar c=>
    rcases h with ⟨r,rfl,hc⟩
    refine ⟨hc,?_,?_,?_⟩
    · intro i
      simp [FValue.toJet,FrozenDyadicJet.thaw,TaylorModel.constant,
        DyadicIvl.Holds,Array.getD_eq_getD_getElem?]
    · intro i j
      simp [FValue.toJet,FrozenDyadicJet.thaw,TaylorModel.constant,
        DyadicIvl.Holds,Array.getD_eq_getD_getElem?]
    · intro k
      simp [FValue.toJet,FrozenDyadicJet.thaw,TaylorModel.constant,
        DyadicIvl.Holds,Array.getD_eq_getD_getElem?]

theorem FValue.add_cert {S:ℤ} {a b:FValue} {x y:TaylorModel (Fin n) (Fin K)} 
    (ha:a.Cert S x) (hb:b.Cert S y) :
    (FValue.jet ((a.toJet n K).add (b.toJet n K) n K)).Cert S (x.add y) := by
  change (((a.toJet n K).add (b.toJet n K) n K).thaw n K).Sound S (x.add y)
  rw [FrozenDyadicJet.add,thaw_freeze]
  exact DyadicJet.add_sound (FValue.cert_sound ha) (FValue.cert_sound hb)

theorem FValue.sub_cert {S:ℤ} (hS:0<S) {a b:FValue} {x y:TaylorModel (Fin n) (Fin K)}
    (ha:a.Cert S x) (hb:b.Cert S y) :
    (FValue.jet ((a.toJet n K).add ((b.toJet n K).scale S ⟨-S,-S⟩ n K) n K)).Cert S (x.add (y.smul (-1))) := by
  change (((a.toJet n K).add ((b.toJet n K).scale S ⟨-S,-S⟩ n K) n K).thaw n K).Sound S _
  rw [FrozenDyadicJet.add,thaw_freeze,FrozenDyadicJet.scale,thaw_freeze]
  have hc : (⟨-S,-S⟩ : DyadicIvl).Holds S (-1) := by simp [DyadicIvl.Holds]
  exact DyadicJet.add_sound (FValue.cert_sound ha) (DyadicJet.scale_sound hS hc (FValue.cert_sound hb))

theorem FValue.mul_scalar_scalar_cert {S:ℤ} (hS:0<S) {a b:DyadicIvl} {x y:TaylorModel (Fin n) (Fin K)}
    (ha:(FValue.scalar a).Cert S x) (hb:(FValue.scalar b).Cert S y) :
    ∃ r t:ℝ,x=TaylorModel.constant r ∧ y=TaylorModel.constant t ∧
      (FValue.scalar (DyadicIvl.mul S a b)).Cert S (TaylorModel.constant (r*t):TaylorModel (Fin n) (Fin K)) := by
  rcases ha with ⟨r,rfl,hr⟩
  rcases hb with ⟨t,rfl,ht⟩
  exact ⟨r,t,rfl,rfl,r*t,rfl,DyadicIvl.mul_holds hS hr ht⟩

theorem FValue.mul_scalar_jet_cert {S:ℤ} (hS:0<S) {a:DyadicIvl} {b:FrozenDyadicJet}
    {x y:TaylorModel (Fin n) (Fin K)}
    (ha:(FValue.scalar a).Cert S x) (hb:(FValue.jet b).Cert S y) :
    ∃ r:ℝ,x=TaylorModel.constant r ∧
      (FValue.jet (b.scale S a n K)).Cert S (y.smul r) := by
  rcases ha with ⟨r,rfl,hr⟩
  refine ⟨r,rfl,?_⟩
  change ((b.scale S a n K).thaw n K).Sound S _
  rw [FrozenDyadicJet.scale,thaw_freeze]
  exact DyadicJet.scale_sound hS hr hb

theorem GraphState.lookup_eq_some_iff {s:GraphState} {i:ℕ} {w:FValue} :
    s.lookup i=some w ↔ s.val[i]?=some (some w) := by
  unfold GraphState.lookup
  cases h:s.val[i]? with
  | none=>simp
  | some o=>cases o <;> simp

theorem GraphState.release_lookup_old {s t:GraphState} {i j:ℕ} {w:FValue}
    (hr:s.release i=some t) (hw:t.lookup j=some w) : s.lookup j=some w := by
  unfold GraphState.release at hr
  cases he:s.refs[i]? with
  | none=>simp [he] at hr
  | some r=>
    by_cases hz:r=0
    · simp [he,hz] at hr
    · simp [he,hz] at hr
      subst t
      rw [GraphState.lookup_eq_some_iff] at hw ⊢
      split at hw
      · simp only [Array.getElem?_setIfInBounds] at hw
        split at hw
        · split at hw <;> simp_all
        · exact hw
      · exact hw

theorem GraphState.release_size {s t:GraphState} {i:ℕ}
    (hr:s.release i=some t) : t.val.size=s.val.size := by
  unfold GraphState.release at hr
  cases he:s.refs[i]? with
  | none=>simp [he] at hr
  | some r=>
    by_cases hz:r=0
    · simp [he,hz] at hr
    · simp [he,hz] at hr
      subst t
      split <;> simp

theorem GraphState.pushRelease_lookup {s t:GraphState} {i j k:ℕ} {w z:FValue}
    (hr:s.pushRelease w i j=some t) (hw:t.lookup k=some z) :
    (k=s.val.size ∧ z=w) ∨ s.lookup k=some z := by
  unfold GraphState.pushRelease at hr
  cases he:({s with val:=s.val.push (some w)}:GraphState).release i with
  | none=>simp [he] at hr
  | some q=>
    simp [he] at hr
    have hh:=GraphState.release_lookup_old he (GraphState.release_lookup_old hr hw)
    rw [GraphState.lookup_eq_some_iff] at hh
    change (s.val.push (some w))[k]?=some (some z) at hh
    rw [Array.getElem?_push] at hh
    split at hh
    · left; rename_i hk; exact ⟨hk,by simpa using hh.symm⟩
    · right; exact GraphState.lookup_eq_some_iff.mpr hh

theorem GraphState.pushRelease_size {s t:GraphState} {i j:ℕ} {w:FValue}
    (hr:s.pushRelease w i j=some t) : t.val.size=s.val.size+1 := by
  unfold GraphState.pushRelease at hr
  cases he:({s with val:=s.val.push (some w)}:GraphState).release i with
  | none=>simp [he] at hr
  | some q=>
    simp [he] at hr
    rw [GraphState.release_size hr,GraphState.release_size he]
    simp

theorem DyadicIvl.zero_holds_eq {S:ℤ} (hS:0<S) {a:DyadicIvl} {r:ℝ}
    (hl:a.lo=0) (hh:a.hi=0) (ha:a.Holds S r) : r=0 := by
  have hs:(S:ℝ)≠0:=by exact_mod_cast hS.ne'
  have hz:(S:ℝ)*r=0:=by
    exact le_antisymm (by simpa [hh] using ha.2) (by simpa [hl] using ha.1)
  exact (mul_eq_zero.mp hz).resolve_left hs

#print axioms FValue.cert_sound
#print axioms FValue.sub_cert
#print axioms GraphState.pushRelease_lookup
#print axioms GraphState.pushRelease_size
end
end ChapterSixVolume
