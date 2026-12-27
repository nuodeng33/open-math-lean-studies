import SecondPoleLinkPeakExtraAlphaRows
import SecondPoleLinkPeakExtraAlphaSparse
import SecondPoleLinkPeakExtraAlphaCertBQF
import SecondPoleLinkPeakExtraAlphaCertQOne
import SecondPoleLinkPeakExtraAlphaCertPOne

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 40000
variable {K : Type} [Field K]

variable [CharZero K]

def Top (a b f g n P Q : K) : Prop :=
  H a b n=0 ∧
    ((∃ v : K, -8*a+v*f=0 ∧ -8*b+v*g=0 ∧
      40*a*b-n/3+v*(2*T b P Q+3*(a*g+b*f))=0) ∨
      (f=0 ∧ g=0 ∧ 2*T b P Q+3*(a*g+b*f)=0))

theorem Low.unit {a b f g s r t c P Q : K} (hg : g≠0)
    (h : Low a (b*g) f g s (r*g) t c P Q) :
    Low a b f 1 s r t c (P*g^2) Q := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · unfold Rows.d4
    unfold Rows.d4 at h4
    apply mul_left_cancel₀ hg
    linear_combination h4
  · unfold Rows.d5
    unfold Rows.d5 at h5
    linear_combination h5
  · unfold Rows.d6
    unfold Rows.d6 at h6
    apply mul_left_cancel₀ hg
    linear_combination h6
  · unfold Rows.d7
    unfold Rows.d7 at h7
    apply mul_left_cancel₀ hg
    linear_combination h7
  · unfold Rows.d8
    unfold Rows.d8 at h8
    linear_combination h8
  · unfold Rows.d9
    unfold Rows.d9 at h9
    apply mul_left_cancel₀ hg
    linear_combination h9
  · unfold Rows.d10
    unfold Rows.d10 at h10
    apply mul_left_cancel₀ hg
    linear_combination h10

theorem Low.remove {a b f s r t c P Q d : K} (hd : d≠0)
    (h : Low (d*a) b (d*f) 1 (d*s) r t c (d*P) (d*Q)) :
    Low a b f 1 s r t c P Q := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · unfold Rows.d4
    unfold Rows.d4 at h4
    apply mul_left_cancel₀ hd
    linear_combination h4
  · unfold Rows.d5
    unfold Rows.d5 at h5
    apply mul_left_cancel₀ hd
    linear_combination h5
  · exact h6
  · unfold Rows.d7
    unfold Rows.d7 at h7
    apply mul_left_cancel₀ hd
    linear_combination h7
  · unfold Rows.d8
    unfold Rows.d8 at h8
    apply mul_left_cancel₀ hd
    linear_combination h8
  · exact h9
  · unfold Rows.d10
    unfold Rows.d10 at h10
    apply mul_left_cancel₀ hd
    linear_combination h10

theorem Top.leading {a b f g n P Q : K} (hg : g≠0)
    (h : Top a (b*g) f g n P Q) :
    a=b*f ∧ (b≠0 → 8*f+20*b^2*(P*g^2)+Q=0) := by
  obtain ⟨z,⟨v,h1,h2,h3⟩|d⟩ := h
  · have ev : v=8*b := by
      apply mul_right_cancel₀ hg
      linear_combination h2
    rw [ev] at h1 h3
    have ea : a=b*f := by linear_combination -h1/8
    subst a
    unfold H at z
    unfold T at h3
    refine ⟨rfl,fun hb=>?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb) hg)
    linear_combination (h3+z/3)/16
  exact (hg d.2.1).elim

#print axioms Top
#print axioms Low.unit
#print axioms Low.remove
#print axioms Top.leading
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 40000
variable {K : Type} [Field K]

variable [CharZero K]

theorem Low.sparse {f s t r c P Q : K} (h : Low 0 0 f 1 s r t c P Q)
    (sep : P*Q=0) : f=0 ∧ s=0 ∧ P=0 ∧ Q=0 := by
  rcases mul_eq_zero.mp sep with k|k
  · subst P
    have d := ChartBQ.reduction _ _ _ _ _ _ h
    exact ⟨ChartBQ.resultF _ d,ChartBQ.resultS _ d,rfl,ChartBQ.resultE _ d⟩
  subst Q
  have d := ChartBP.reduction _ _ _ _ _ _ h
  exact ⟨ChartBP.resultF _ d,ChartBP.resultS _ d,ChartBP.resultE _ d,rfl⟩

theorem Low.first {f s b t r c P : K}
    (h : Low (b*f) b f 1 s r t c P 0) (hp : P≠0)
    (v : 8*f+20*b^2*P+0=0) : False := by
  let u := -5*b^2/2
  let e := s/P-r*u
  have k : f=P*u := by unfold u;linear_combination v/8
  have es : s=P*(r*u+e) := by
    rw [show r*u+e=s/P by unfold e;ring,mul_div_cancel₀ _ hp]
  have ha : b*f=P*(b*u) := by rw [k];ring
  have ht : Low (P*(b*u)) b (P*u) 1 (P*(r*u+e)) r t c (P*1) (P*0) := by
    rw [←ha,←k,←es,mul_one,mul_zero]
    exact h
  exact ChartP.resultOne _ (ChartP.reduction b t r c e (Low.remove hp ht))

theorem Low.second {f s b t r c Q : K}
    (h : Low (b*f) b f 1 s r t c 0 Q) (hq : Q≠0)
    (v : 8*f+20*b^2*0+Q=0) : False := by
  let u := -(1:K)/8
  let e := s/Q-r*u
  have k : f=Q*u := by unfold u;linear_combination v/8
  have es : s=Q*(r*u+e) := by
    rw [show r*u+e=s/Q by unfold e;ring,mul_div_cancel₀ _ hq]
  have ha : b*f=Q*(b*u) := by rw [k];ring
  have ht : Low (Q*(b*u)) b (Q*u) 1 (Q*(r*u+e)) r t c (Q*0) (Q*1) := by
    rw [←ha,←k,←es,mul_one,mul_zero]
    exact h
  exact ChartQ.resultOne _ (ChartQ.reduction b t r c e (Low.remove hq ht))

theorem Low.collapse {a b f g s r t c n P Q : K}
    (h : Low a b f g s r t c P Q) (hg : g≠0) (top : Top a b f g n P Q)
    (sep : P*Q=0) :
    a=0 ∧ f=0 ∧ n=0 ∧ P=0 ∧ Q=0 := by
  let d := b/g
  let l := r/g
  have hd : d*g=b := div_mul_cancel₀ _ hg
  have hl : l*g=r := div_mul_cancel₀ _ hg
  rw [←hd,←hl] at h
  rw [←hd] at top
  obtain ⟨ea,eb⟩ := top.leading hg
  have k := Low.unit hg h
  have y : P*g^2*Q=0 := by rw [mul_right_comm,sep,zero_mul]
  have z : f=0 ∧ P*g^2=0 ∧ Q=0 := by
    rw [ea] at k
    by_cases de : d=0
    · rw [de,zero_mul] at k
      obtain ⟨x,_,p,q⟩ := k.sparse y
      exact ⟨x,p,q⟩
    have v := eb de
    by_cases p : P*g^2=0
    · rw [p] at k v
      by_cases q : Q=0
      · exact ⟨by linear_combination (v-q)/8,p,q⟩
      exact (k.second q v).elim
    have q := (mul_eq_zero.mp y).resolve_left p
    rw [q] at k v
    exact (k.first p v).elim
  have a0 : a=0 := by rw [ea,z.1,mul_zero]
  have n0 := top.1
  rw [H,a0,mul_zero,zero_mul,zero_add] at n0
  exact ⟨a0,z.1,n0,(mul_eq_zero.mp z.2.1).resolve_right (pow_ne_zero _ hg),z.2.2⟩

#print axioms Low.sparse
#print axioms Low.first
#print axioms Low.second
#print axioms Low.collapse
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
