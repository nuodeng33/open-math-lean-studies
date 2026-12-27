import SecondPoleLinkColumnSlots

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Column
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

variable {R E : Type} [CommRing R] [Nontrivial R] [Field E] [CharZero E]
  {g : Grade R} (p : Column R E g)

/-- The pure quadratic is obtained solely by reading four compressed
coefficient pairs of Y and the actual monic divisions. -/
theorem projected_polynomial {Y T : R[X]} (hY : Centered Y 32) (ht : Centered T 12)
    (hT : g.Good T) (hO : g.Good (Y%ₘT))
    (hV : g.Good (vOf Y T)) (hP : g.Good (pOf Y T))
    (hW : g.Good (wOf Y T)) (hL : g.Good (lOf Y T))
    (hzero : T.coeff 0=0) (hfour : T.coeff 4=0)
    (hl : p.d (lOf Y T) 1=0) (h2 : p.d (pOf Y T) 2=0)
    (h0 : p.d (shiftR0 (Y/ₘT) (vOf Y T)) 1=0) (ha : 8*p.d T 2-3*p.d Y 7=0) :
    let m := p.b Y 7
    let i := p.b Y 6
    let j := p.b Y 5
    let y := p.d Y 7
    let q := p.d Y 6
    let k := p.d Y 5
    let z := p.d Y 4
    let t := p.b T 2
    (-7)*y*m^3/12+4*y*m*i/3-5*y*j/8+2*m^2*q/3-m*k-2*q*i/3+
      2*(k/2-3*y*i/8)*t-(q-7*y*m/8)*t^2+z=0 := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let F := T*T
  let O := Y%ₘT
  change g.Good V at hV
  change g.Good P at hP
  change g.Good W at hW
  change g.Good O at hO
  have hv : Centered V 8 := v_top hY ht
  have hf : Centered F 24 := ht.mul ht
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have ho : O.natDegree≤11 := Nat.le_of_lt_succ (rem_bound ht.monic ht.degree (by decide))
  have bT₀ : p.b T 0=0 := by change p.fst (T.coeff 0)=0;rw [hzero,p.fst_zero]
  have bT₁ : p.b T 1=0 := by change p.fst (T.coeff 4)=0;rw [hfour,p.fst_zero]
  have bT₃ : p.b T 3=1 := by change p.fst (T.coeff 12)=1;rw [ht.top,p.fst_one]
  have bV₂ : p.b V 2=1 := by change p.fst (V.coeff 8)=1;rw [hv.top,p.fst_one]
  have bF₆ : p.b F 6=1 := by change p.fst (F.coeff 24)=1;rw [hf.top,p.fst_one]
  have bT (n : ℕ) (hn : 3<n) : p.b T n=0 := p.b_above ht.degree.le _ (by omega)
  have dT (n : ℕ) (hn : 2<n) : p.d T n=0 := p.d_above ht.degree.le _ (by omega)
  have bV (n : ℕ) (hn : 2<n) : p.b V n=0 := p.b_above hv.degree.le _ (by omega)
  have dV (n : ℕ) (hn : 1<n) : p.d V n=0 := p.d_above hv.degree.le _ (by omega)
  have bP (n : ℕ) (hn : 2<n) : p.b P n=0 := p.b_above hp _ (by omega)
  have dP (n : ℕ) (hn : 2<n) : p.d P n=0 := p.d_above hp _ (by omega)
  have bF (n : ℕ) (hn : 6<n) : p.b F n=0 := p.b_above hf.degree.le _ (by omega)
  have dF (n : ℕ) (hn : 5<n) : p.d F n=0 := p.d_above hf.degree.le _ (by omega)
  have hfg : g.Good F := g.good_mul hT hT
  have he : Y=O+T*P+F*V := (v_decompose Y T).symm
  have hYb (n : ℕ) (hn : 3≤n) : p.b Y n=p.b (T*P) n+p.b (F*V) n := by
    have hh := g.good_mul hT hP
    rw [he,p.b_add (g.good_add hO hh) (g.good_mul hfg hV),p.b_add hO hh,
        p.b_above ho _ (by omega),zero_add]
  have hYd (n : ℕ) (hn : 3≤n) : p.d Y n=p.d (T*P) n+p.d (F*V) n := by
    have hh := g.good_mul hT hP
    rw [he,p.d_add (g.good_add hO hh) (g.good_mul hfg hV),p.d_add hO hh,
        p.d_above ho _ (by omega),zero_add]
  let D := p.b T 2
  let A := p.d T 2
  let S := p.d T 1
  let U := p.d T 0
  have b3 : p.b F 3=0 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁]
  have b4 : p.b F 4=D^2 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,D,pow_two]
  have b5 : p.b F 5=2*D := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,D]
    ring
  have d2 : p.d F 2=2*D*U := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,D,U]
    ring
  have d3 : p.d F 3=2*U+2*D*S := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,D,U,S]
    ring
  have d4 : p.d F 4=2*S+2*D*A := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,bT,D,S,A]
    ring
  have d5 : p.d F 5=2*A := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,bT,dT,A]
    ring
  obtain ⟨hD,hG,hS⟩ := p.pure_W_entries hY ht hV hW hL hl
  have hR : p.d P 1=p.d V 1*p.b P 2 := p.pure_intercept_remainder hY ht hP hV h2 h0
  change p.d P 2=0 at h2
  refine pure_polynomial (p.b Y 7) (p.b Y 6) (p.b Y 5) (p.d Y 7) (p.d Y 6)
    (p.d Y 5) (p.d Y 4) D (p.b V 1) (p.b V 0) (p.b W 0) (p.d W 0) (p.b P 2)
    A (p.d V 1) (p.d V 0) S U ?_ ?_ ?_ hD ?_ hG ?_ hS ?_ ?_ ha
  · rw [hYb 7 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5]
  · rw [hYb 6 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5]
    ring
  · rw [hYb 5 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5]
    ring
  · rw [hYd 7 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring
  · rw [hYd 6 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring
  · rw [hYd 5 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring
  · rw [hYd 4 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring

#print axioms projected_polynomial
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Column

