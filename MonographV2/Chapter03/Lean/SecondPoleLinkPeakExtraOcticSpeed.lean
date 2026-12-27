import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraAlphaRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
variable {K : Type} [Field K] [CharZero K] {w : Point K}

theorem System.direct (h : System w) (d : w.d=1) (p : w.P=0) (q : w.Q=0)
    (hn : H w.a w.b w.n=0) (e : w.e= -6*T w.b 0 w.L) :
    Alpha.Low w.a w.b w.f w.g w.s w.r w.t w.c 0 w.L := by
  have n : w.n= -120*w.a*w.b := by unfold H at hn;linear_combination hn
  obtain ⟨k4,k5,k6,k7,k8,k9,k10⟩ := h
  constructor
  · simp only [value4,d,p,q,n,e,T] at k4
    unfold Alpha.Rows.d4
    linear_combination k4/27
  · simp only [value5,d] at k5
    unfold Alpha.Rows.d5
    linear_combination k5/3
  · simp only [value6,d,p,q] at k6
    unfold Alpha.Rows.d6
    linear_combination k6/3
  · simp only [value7,d,p,q,n,e,T] at k7
    unfold Alpha.Rows.d7
    linear_combination k7/18
  · simp only [value8,d] at k8
    unfold Alpha.Rows.d8
    linear_combination k8/3
  · simp only [value9,d,p,q] at k9
    unfold Alpha.Rows.d9
    linear_combination k9/9
  · simp only [value10,d,p,q,n,e,T] at k10
    unfold Alpha.Rows.d10
    linear_combination k10/6

#print axioms System.direct

theorem System.swapped (h : System w) (d : w.d=1) (u : w.L=0)
    (hn : H w.b w.a w.n=0) (e : w.e= -6*T w.a w.P w.Q) :
    Alpha.Low w.b w.a w.g w.f w.r w.s w.t w.c w.P w.Q := by
  have n : w.n= -120*w.b*w.a := by unfold H at hn;linear_combination hn
  obtain ⟨k4,k5,k6,k7,k8,k9,k10⟩ := h
  constructor
  · simp only [value4,d,u,n,e,T] at k4
    unfold Alpha.Rows.d4
    linear_combination k4/27
  · simp only [value6,d] at k6
    unfold Alpha.Rows.d5
    linear_combination k6/3
  · simp only [value5,d,u] at k5
    unfold Alpha.Rows.d6
    linear_combination k5/3
  · simp only [value7,d,u,n,e,T] at k7
    unfold Alpha.Rows.d7
    linear_combination k7/18
  · simp only [value9,d] at k9
    unfold Alpha.Rows.d8
    linear_combination k9/9
  · simp only [value8,d,u] at k8
    unfold Alpha.Rows.d9
    linear_combination k8/3
  · simp only [value10,d,u,n,e,T] at k10
    unfold Alpha.Rows.d10
    linear_combination k10/6

#print axioms System.swapped

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}


theorem Data.product_bound (h : Data v μ δ I J x Y T V W P L)
    {f g : K} (hf : v f≤I) (hg : v g≤I) : v (μ*f*g)<1 := by
  rw [map_mul,map_mul,mul_assoc]
  have u := h.scale.pair.trans_lt h.scale.small
  rw [sq] at u
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hf hg zero_le zero_le) zero_le).trans_lt u

theorem Data.velocity [CharZero K] (h : Data v μ δ I J x Y T V W P L)
    {A : K} (le : v A≤I) (ed : μ*x.d=1) :
    v (μ*A*V 6)<1 ∧ v (μ^2*A*V 2)<1 ∧ v (μ*Y 30*V 6)<1 ∧
    v (μ*V 4-(-2))<1 ∧ v (μ*Final.termM6 V-(-2))<1 := by
  have a : v (V 6)≤I := by
    have e : v (μ^0*V 6)≤I := h.v2.line.bound h.scale.small.le
    rwa [pow_zero,one_mul] at e
  have b : v (μ*V 2)≤I := by
    have e : v (μ^1*V 2)≤I := h.v6.line.bound h.scale.small.le
    rwa [pow_one] at e
  have c : v (Y 30)≤I := by
    rw [h.source.tag2,map_mul]
    exact (mul_le_of_le_one_left zero_le (h.target 30)).trans h.z
  have e : v (μ*V 4-(-2))<1 := by
    have k : v (μ^1*V 4-(-2*(μ*x.d)))≤δ*1 := h.v4.line.delta
    rw [ed,pow_one,mul_one,mul_one] at k
    exact k.trans_lt h.scale.small
  refine ⟨h.product_bound le a,?_,h.product_bound c a,e,?_⟩
  · rw [show μ^2*A*V 2=μ*A*(μ*V 2) by ring]
    exact h.product_bound le b
  rw [show μ*Final.termM6 V-(-2)=μ*V 4-(-2)-μ*V 6*V 6 by unfold Final.termM6;ring]
  exact v.map_sub_lt e (h.product_bound a a)

theorem Data.odd_velocity [CharZero K] (h : Data v μ δ I J x Y T V W P L)
    {A B t s r : K} (k : Radius v μ (v A) (v B) x t 0 s r) :
    v (μ*A*Final.termM5 V/B-(-2*(μ*(-x.y 29/8)*A^2/B)*(x.a/A)))<1 := by
  have ha : A≠0 := v.pos_iff.mp k.cond.a
  have hb : B≠0 := v.pos_iff.mp k.cond.b
  have aa : Size v (v A) A := ⟨le_rfl⟩
  have z := Radius.z v x
  have p := ((aa.mul k.a).mul k.b).tiny k.cond.b21 rfl
  have q := ((aa.mul k.b).mul z).tiny k.cond.b111 rfl
  have w := (aa.mul z).tiny k.cond.b11 rfl
  have n6 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (k.num 6 (by decide)).le
  have n4 : v 4=1 := by simpa only [Nat.cast_ofNat] using k.num 4 (by decide)
  have n3 : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  have n : v (31/96)≤1 := by simpa only [Nat.cast_ofNat] using k.rational 31 96 (by decide) (by decide)
  have a := p.right n6
  have b := q.right (show v (x.y 30/4)≤1 by rw [map_div₀,n4,div_one];exact k.label _)
  have c := w.right (show v (x.y 27/3)≤1 by rw [map_div₀,n3,div_one];exact k.label _)
  have d := ((w.right n).right (k.label 30)).right (k.label 29)
  have j := (((a.add b).add c).sub d).lt
  rw [show μ*A*Final.termM5 V/B-(-2*(μ*(-x.y 29/8)*A^2/B)*(x.a/A))=
    μ*(A*x.a*x.b*6+A*x.b*x.z*(x.y 30/4)+A*x.z*(x.y 27/3)-
      A*x.z*(31/96)*x.y 30*x.y 29)/B by
      rw [Final.termM5,h.source.solveV2,h.source.solveV3,h.source.solveV5]
      field_simp
      ring]
  rw [map_div₀,div_lt_one₀ k.cond.b]
  exact j

#print axioms Data.product_bound
#print axioms Data.velocity
#print axioms Data.odd_velocity
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
