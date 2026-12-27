import MaskedDyadicOps
import SignedGraphGlobalTail
import DyadicGraphSoundCore
namespace ChapterSixVolume
noncomputable section
variable {n K:ℕ}

/-- Only the fields genuinely retained by the mask are compared. Omitted
Hessian entries may be arbitrary placeholders and are never reduced. -/
def MaskedFieldsEq (M:Finset (Fin n×Fin n)) (D E:DyadicJet (Fin n) (Fin K)):Prop:=
  D.c=E.c ∧ (∀ i,D.a i=E.a i) ∧ (∀ p∈M,D.H p.1 p.2=E.H p.1 p.2) ∧
  (∀ f,D.k f=E.k f)

theorem maskedSound_transfer {M:Finset (Fin n×Fin n)} {D E:DyadicJet (Fin n) (Fin K)}
    {rest S:ℤ} {x: TaylorModel (Fin n) (Fin K)} (he:MaskedFieldsEq M D E)
    (h:MaskedSound M E rest S x):MaskedSound M D rest S x:=by
  refine ⟨?_,?_,?_,h.2.2.2.1,?_⟩
  · rw [he.1];exact h.1
  · intro i;rw [he.2.1 i];exact h.2.1 i
  · intro p hp;rw [he.2.2.1 p hp];exact h.2.2.1 p hp
  · intro f;rw [he.2.2.2 f];exact h.2.2.2.2 f

theorem maskedSound_affine {M:Finset (Fin n×Fin n)} {D:DyadicJet (Fin n) (Fin K)}
    {S:ℤ} {x:TaylorModel (Fin n) (Fin K)} (h:D.Sound S x)
    (hH:∀ i j,x.H i j=0):MaskedSound M D 0 S x:=by
  refine ⟨h.1,h.2.1,fun p _=>h.2.2.1 p.1 p.2,?_,h.2.2.2⟩
  simp [maskedRest,hH]

/-- Direct prefix certificate over the genuine DAG, keeping only indices
and the designated numerical data table. No equality of large live
states is ever needed. All earlier active models are zero in not-yet-used
noise coordinates by structural induction, even if their conservative
numeric intervals are not literally zero there. -/
def MaskedPrefixInvariant (M:Finset (Fin n×Fin n))
    (D:ℕ→DyadicJet (Fin n) (Fin K)) (rest:ℕ→ℤ) (S:ℤ)
    (active:ℕ→Prop) (target:ℕ→ℝ) (p next:ℕ)
    (v:Fin n→ℝ) (u:Fin K→ℝ)
    (models:ℕ→TaylorModel (Fin n) (Fin K)):Prop:=
  (∀ f,|u f|≤1) ∧ ∀ i,i<p→active i→
    MaskedSound M (D i) (rest i) S (models i) ∧
    (models i).eval v u=target i ∧
    (∀ f:Fin K,next≤f.val→(models i).k f=0)

theorem maskedPrefix_zero (M:Finset (Fin n×Fin n))
    (D:ℕ→DyadicJet (Fin n) (Fin K)) (rest:ℕ→ℤ) (S:ℤ)
    (active:ℕ→Prop) (target:ℕ→ℝ) (v:Fin n→ℝ):
    MaskedPrefixInvariant M D rest S active target 0 0 v (fun _=>0) (fun _=>TaylorModel.constant 0):=by
  refine ⟨by simp,?_⟩
  intro i hi
  omega

theorem maskedPrefix_push {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (m: TaylorModel (Fin n) (Fin K))
    (hm:active p→MaskedSound M (D p) (rest p) S m ∧ m.eval v u=target p ∧
      (∀ f:Fin K,next≤f.val→m.k f=0)):
    MaskedPrefixInvariant M D rest S active target (p+1) next v u (Function.update models p m):=by
  refine ⟨h.1,?_⟩
  intro i hi ha
  by_cases hp:i=p
  · subst i
    rw [Function.update_self]
    exact hm ha
  · rw [Function.update_of_ne hp]
    exact h.2 i (by omega) ha

theorem maskedPrefix_skip {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (hskip:¬active p):
    MaskedPrefixInvariant M D rest S active target (p+1) next v u models:=by
  refine ⟨h.1,?_⟩
  intro i hi ha
  have hlt : i < p := by
    by_contra! hn
    have he : i = p := by omega
    exact hskip (he ▸ ha)
  exact h.2 i hlt ha

theorem maskedPrefix_add {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (hS:0<S) (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (i j:ℕ) (hi:i<p) (hj:j<p) (hai:active i) (haj:active j)
    (hD:MaskedFieldsEq M (D p) ((D i).add (D j))) (hr:rest p=rest i+rest j)
    (ht:target p=target i+target j):
    MaskedPrefixInvariant M D rest S active target (p+1) next v u
      (Function.update models p ((models i).add (models j))):=by
  have hx:=h.2 i hi hai; have hy:=h.2 j hj haj
  apply maskedPrefix_push h
  intro _
  refine ⟨?_,?_,?_⟩
  · rw [hr]
    exact maskedSound_transfer hD (masked_add_sound hS hx.1 hy.1)
  · rw [TaylorModel.add_eval,hx.2.1,hy.2.1,ht]
  · intro f hf
    simp [TaylorModel.add,hx.2.2 f hf,hy.2.2 f hf]

theorem maskedPrefix_scale {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (hS:0<S) (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (i:ℕ) (hi:i<p) (hai:active i) (C:DyadicIvl) (c:ℝ) (hc:C.Holds S c)
    (hD:MaskedFieldsEq M (D p) ((D i).scale S C)) (hr:rest p=maskedScaleRest C (rest i) S)
    (ht:target p=c*target i):
    MaskedPrefixInvariant M D rest S active target (p+1) next v u
      (Function.update models p ((models i).smul c)):=by
  have hx:=h.2 i hi hai
  apply maskedPrefix_push h
  intro _
  refine ⟨?_,?_,?_⟩
  · rw [hr]
    exact maskedSound_transfer hD (masked_scale_sound hS hc hx.1)
  · rw [TaylorModel.smul_eval,hx.2.1,ht]
  · intro f hf
    simp [TaylorModel.smul,hx.2.2 f hf]

/-- The original graph subtraction is a signed scale by -1 followed
by addition, without assigning another noise coordinate. -/
theorem maskedPrefix_sub {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (hS:0<S) (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (i j:ℕ) (hi:i<p) (hj:j<p) (hai:active i) (haj:active j)
    (hD:MaskedFieldsEq M (D p) ((D i).add ((D j).scale S ⟨-S,-S⟩)))
    (hr:rest p=rest i+maskedScaleRest ⟨-S,-S⟩ (rest j) S)
    (ht:target p=target i-target j):
    MaskedPrefixInvariant M D rest S active target (p+1) next v u
      (Function.update models p ((models i).add ((models j).smul (-1)))):=by
  have hx:=h.2 i hi hai;have hy:=h.2 j hj haj
  have hneg:(⟨-S,-S⟩:DyadicIvl).Holds S (-1):=by simp [DyadicIvl.Holds]
  have hys:=masked_scale_sound hS hneg hy.1
  apply maskedPrefix_push h
  intro _
  refine ⟨?_,?_,?_⟩
  · rw [hr]
    exact maskedSound_transfer hD (masked_add_sound hS hx.1 hys)
  · rw [TaylorModel.add_eval,TaylorModel.smul_eval,hx.2.1,hy.2.1,ht]
    ring
  · intro f hf
    simp [TaylorModel.add,TaylorModel.smul,hx.2.2 f hf,hy.2.2 f hf]

theorem maskedPrefix_affine {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (m: TaylorModel (Fin n) (Fin K)) (hm:(D p).Sound S m)
    (hH:∀ i j,m.H i j=0) (hk:∀ f,m.k f=0) (hr:rest p=0) (he:m.eval v u=target p):
    MaskedPrefixInvariant M D rest S active target (p+1) next v u
      (Function.update models p m):=by
  apply maskedPrefix_push h
  intro _
  rw [hr]
  exact ⟨maskedSound_affine hm hH,he,fun f _=>hk f⟩

/-- One genuine nonlinear DAG operation, with a single shared fresh
noise chosen by exact Taylor remainder soundness. This is the reusable
induction step needed by all boxes, not a synthetic scalar result. -/
theorem maskedPrefix_mul {M:Finset (Fin n×Fin n)}
    {D:ℕ→DyadicJet (Fin n) (Fin K)} {rest:ℕ→ℤ} {S:ℤ}
    {active:ℕ→Prop} {target:ℕ→ℝ} {p next:ℕ}
    {v:Fin n→ℝ} {u:Fin K→ℝ}
    {models:ℕ→TaylorModel (Fin n) (Fin K)}
    (hS:0<S) (hv:∀ j,|v j|≤1)
    (h:MaskedPrefixInvariant M D rest S active target p next v u models)
    (i j:ℕ) (hi:i<p) (hj:j<p) (hai:active i) (haj:active j) (hnK:next<K)
    (hD:MaskedFieldsEq M (D p) (maskedMulJet M (D i) (D j) (rest i) (rest j) S ⟨next,hnK⟩))
    (hr:rest p=maskedMulRest M (D i) (D j) (rest i) (rest j) S)
    (ht:target p=target i*target j):
    ∃ u' models',MaskedPrefixInvariant M D rest S active target (p+1) (next+1) v u' models':=by
  classical
  let f:Fin K:=⟨next,hnK⟩
  let N:ℕ→TaylorModel (Fin n) (Fin K):=fun k=>
    if k<p∧active k then models k else TaylorModel.constant 0
  have hn (k:ℕ) (hk:k<p) (ha:active k):N k=models k:=by simp [N,hk,ha]
  have hzero:∀ k,(N k).k f=0:=by
    intro k
    by_cases hk:k<p∧active k
    · rw [hn k hk.1 hk.2]
      exact (h.2 k hk.1 hk.2).2.2 f (by rfl)
    · simp [N,hk,TaylorModel.constant]
  have hx:=h.2 i hi hai; have hy:=h.2 j hj haj
  have hxs:MaskedSound M (D i) (rest i) S (N i):=by rw [hn i hi hai];exact hx.1
  have hys:MaskedSound M (D j) (rest j) S (N j):=by rw [hn j hj haj];exact hy.1
  let B:ℝ:=(maskedFreshBound M (D i) (D j) (rest i) (rest j) S:ℝ)/S
  have hB:=maskedFreshBound_sound hS hxs hys
  obtain ⟨u',hu',hpres,he⟩:=signedGraph_mulAt_step N i j B f hzero hB v u hv h.1
  let m:=(N i).mulAt (N j) B f
  have hm:MaskedSound M (D p) (rest p) S m:=by
    rw [hr]
    exact maskedSound_transfer hD (masked_mul_sound hS hxs hys f (hzero i) (hzero j))
  have hnewEval:m.eval v u'=target p:=by
    rw [show m.eval v u'=(N i).eval v u*(N j).eval v u from he,
      hn i hi hai,hn j hj haj,hx.2.1,hy.2.1,ht]
  have hold:MaskedPrefixInvariant M D rest S active target p (next+1) v u' models:=by
    refine ⟨hu',?_⟩
    intro k hk ha
    have hs:=h.2 k hk ha
    refine ⟨hs.1,?_,?_⟩
    · have hp:=hpres k
      rw [hn k hk ha] at hp
      exact hp.trans hs.2.1
    · intro f' hf'
      exact hs.2.2 f' (by omega)
  refine ⟨u',Function.update models p m,maskedPrefix_push hold m (fun _=>⟨hm,hnewEval,?_⟩)⟩
  intro f' hf'
  have hne:f'≠f:=by intro hh;rw [hh] at hf';change next+1≤next at hf';omega
  have hxi:(N i).k f'=0:=by rw [hn i hi hai];exact hx.2.2 f' (by omega)
  have hyj:(N j).k f'=0:=by rw [hn j hj haj];exact hy.2.2 f' (by omega)
  simp [m,TaylorModel.mulAt,hxi,hyj,hne]

#print axioms maskedPrefix_push
#print axioms maskedPrefix_add
#print axioms maskedPrefix_scale
#print axioms maskedPrefix_mul
end
end ChapterSixVolume
