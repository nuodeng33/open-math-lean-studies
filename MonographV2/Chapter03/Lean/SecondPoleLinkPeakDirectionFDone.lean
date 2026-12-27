import SecondPoleLinkPeakDirectionFLimits



namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

def condition {K : Type} [CommRing K] (x : Fin 13→K) :=
  x 0*(5184*(103680*valC10 x-valL x*valC8 x)-valS x*valC5 x-valR x*valC6 x)+
    2*valC4 x*valX x

structure Limit {K : Type} [Field K] (x : Fin 13→K) : Prop where
  p0 : valP0 x=0
  p1 : valP1 x=0
  p2 : valP2 x=0
  p3 : valP3 x=0
  d4 : valD4 x=0
  d5 : valD5 x=0
  d6 : valD6 x=0
  d8 : valD8 x=0
  d9 : valD9 x=0
  d10 : valD10 x=0
  extra : condition x=0

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} {b v : K}
    [CharP (ResidueField V.valuationSubring) 31]

theorem condition_limit (p : Base x) (t : Scaling V weights x)
    (b0 : Leads t 0 b 7) (eq : determinant x b=0) : condition t.head=0 := by
  have n40 : Leads t 0 (40:K) 40 := Leads.of_nat t 40
  have n2 : Leads t 0 (2:K) 2 := Leads.of_nat t 2
  have n6 : Leads t 0 (103680:K) 103680 := Leads.of_nat t 103680
  have n5 : Leads t 0 (5184:K) 5184 := Leads.of_nat t 5184
  have h31 : (31:ResidueField V.valuationSubring)=0 := by
    simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  have one : (40:ResidueField V.valuationSubring)*7=1 := by linear_combination 9*h31
  have u := n40.mul b0
  rw [one] at u
  have a : Leads t 2 (x 0) (t.head 0) := Leads.coord _ _
  have h := (n6.mul (estimateC10 p t)).sub ((estimateL t).mul (estimateC8 p t))
  have g := (n5.mul h).sub ((estimateS t).mul (estimateC5 p t))
  have r := (estimateC6 p t).add (((n2.mul a).mul (estimateC4 p t)).advance
    (j:=2) (by decide))
  have y := (a.mul u).mul (g.sub ((estimateR t).mul r))
  have w := (n2.mul (estimateC4 p t)).mul (estimateX t)
  have q := (y.add w).zero eq
  rw [mul_one,add_zero] at q
  exact q

theorem Poles.project (p : Poles x v) (t : Scaling V weights x)
    (b0 : Leads t 0 b 7) (v0 : Leads t 0 v 0) (eq : determinant x b=0) :
    Limit t.head := by
  have k (i : Fin 11) (hi : 4 ≤ i.val) (d : ℕ) (a c : ResidueField V.valuationSubring)
      (q : Leads t d (readPoly x (fixed i)) a) (r : Leads t d (readPoly x (slope i)) c) :
      c=0 := by
    have z := v0.mul q
    rw [zero_add] at z
    have e := (z.add r).zero (p.eq i hi)
    rwa [zero_mul,zero_add] at e
  refine ⟨(estimateP0 p.toBase t).zero (p.row 0 (by decide)),
    (estimateP1 p.toBase t).zero (p.row 1 (by decide)),
    (estimateP2 p.toBase t).zero (p.row 2 (by decide)),
    (estimateP3 p.toBase t).zero (p.row 3 (by decide)),?_,?_,?_,?_,?_,?_,
    condition_limit p.toBase t b0 eq⟩
  · exact k 4 (by decide) _ _ _ (estimateC4 p.toBase t) (estimateD4 t)
  · exact k 5 (by decide) _ _ _ (estimateC5 p.toBase t) (estimateD5 t)
  · exact k 6 (by decide) _ _ _ (estimateC6 p.toBase t) (estimateD6 t)
  · exact k 8 (by decide) _ _ _ (estimateC8 p.toBase t) (estimateD8 p.toBase t)
  · exact k 9 (by decide) _ _ _ (estimateC9 p.toBase t) (estimateD9 p.toBase t)
  · exact k 10 (by decide) _ _ _ (estimateC10 p.toBase t) (estimateD10 p.toBase t)

#print axioms condition
#print axioms condition_limit
#print axioms Poles.project
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Scalar elimination on the f=1,c polar chart. The last compensated
equation becomes an invertible multiple of the square of a. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

section
variable {K : Type} [Field K] [CharP K 31] {x : Fin 13→K}

theorem Limit.zero_a (h : Limit x) : x 0=0 ∧ x 2=0 ∧ x 5=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have s : x 7=0 := by simpa [valD5] using h.d5
  have r : x 12=0 := by simpa [valD6] using h.d6
  have p := h.d8
  have q := h.d10
  unfold valD8 at p
  unfold valD10 at q
  rw [s] at p
  rw [s,r] at q
  have e : x 2^2+5*x 0+x 5=0 := by
    linear_combination -p+(x 2^2+x 0+x 5)*h31
  have d : x 2^2=10*x 0 := by
    linear_combination 2*(q-10*e)+(-x 2^2+2*x 0)*h31
  have t : x 5= -15*x 0 := by linear_combination e-d
  have a : x 0=0 := by
    by_contra ha
    have ax : 15*x 0*x 3=0 := h.d4
    have z := (mul_eq_zero.mp ax).resolve_left
      (mul_ne_zero (cast31 (n:=15) (by decide)) ha)
    have g := h.d9
    unfold valD9 at g
    rw [z,s,r] at g
    have b : x 10=x 0*x 2 := by
      apply mul_left_cancel₀ (cast31 (K:=K) (n:=25) (by decide))
      linear_combination g-16*x 2*d-6*x 0*x 2*h31
    have k := h.extra
    unfold condition valC10 valL valC8 valS valC5 valR valC6 valC4 valX at k
    rw [z,s,r,t,b] at k
    have e0 : 20965350168*x 0^2=0 := by
      linear_combination (312*x 2^2+1071722592*x 0)*d-k
    exact mul_ne_zero (cast31 (n:=20965350168) (by decide)) (pow_ne_zero _ ha) e0
  rw [a,mul_zero] at d t
  exact ⟨a,eq_zero_of_pow_eq_zero d,t⟩

theorem Limit.empty (h : Limit x) : ∀ i,0<weights i → x i=0 := by
  obtain ⟨a,d,t⟩ := h.zero_a
  have s : x 7=0 := by simpa [valD5] using h.d5
  have r : x 12=0 := by simpa [valD6] using h.d6
  have h0 := h.p0
  have h1 := h.p1
  have h2 := h.p2
  have h3 := h.p3
  unfold valP0 at h0
  unfold valP1 at h1
  unfold valP2 at h2
  unfold valP3 at h3
  rw [a,d] at h0 h2
  rw [a,d,s] at h1 h3
  have g : x 11=0 := (mul_eq_zero.mp (show 21*x 11=0 by linear_combination h0)).resolve_left
    (cast31 (n:=21) (by decide))
  have xx : 44*x 3^2=0 := by linear_combination 26*h1-16*h3
  have z := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp xx).resolve_left (cast31 (n:=44) (by decide)))
  rw [z] at h1 h2
  have u : x 6=0 := (mul_eq_zero.mp (show 16*x 6=0 by linear_combination h1)).resolve_left
    (cast31 (n:=16) (by decide))
  have b : x 10=0 := (mul_eq_zero.mp (show 6*x 10=0 by linear_combination h2)).resolve_left
    (cast31 (n:=6) (by decide))
  intro i hi
  fin_cases i
  · exact a
  · exact absurd hi (by decide)
  · exact d
  · exact z
  · exact absurd hi (by decide)
  · exact t
  · exact u
  · exact s
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact b
  · exact g
  · exact r

#print axioms Limit.zero_a
#print axioms Limit.empty
end
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- For f=1 the normalized vector is bounded in either c chart. Only the
pole chart uses the determinant from the original equations. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_iff hasPole)
open Endpoints

variable {K Γ : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    [CharP (ResidueField V.valuationSubring) 31]

set_option maxHeartbeats 620000 in
theorem Chart.no_f_bound (p : Chart V A L z 1 none 0)
    (hu : hasPole V (z 4)=false) (hb : picture V z 8=7) (hd : picture V z 0=0)
    (hg : picture V z 9=0) (hr : picture V z 10=0) (hs : picture V z 5=0)
    (ht : picture V z 3=0) (hz : picture V z 4=0) (hx : picture V z 1=0) : False := by
  have a : V A<1 := p.md.prior 0 (by decide)
  have f : z 2=1 := p.md.one
  have w : z 7=1 := p.od.one
  have d := (ground_iff V (p.bound 0 (by decide) (by decide))).mp (show ground V (z 0)=0 from hd)
  have x := (ground_iff V (p.bound 1 (by decide) (by decide))).mp (show ground V (z 1)=0 from hx)
  have t := (ground_iff V (p.bound 3 (by decide) (by decide))).mp (show ground V (z 3)=0 from ht)
  have s := (ground_iff V (p.bound 5 (by decide) (by decide))).mp (show ground V (z 5)=0 from hs)
  have g := (ground_iff V (p.bound 9 (by decide) (by decide))).mp (show ground V (z 9)=0 from hg)
  have r := (ground_iff V (p.bound 10 (by decide) (by decide))).mp (show ground V (z 10)=0 from hr)
  have bb := p.bound 8 (by decide) (by decide)
  have b := aligned_f V (z 8) bb hb
  have bu : V (z 4)≤1 := by simpa [hasPole] using hu
  rw [picture_u,hu] at hz
  have u := (ground_iff V bu).mp hz
  have q : ∀ j,liftRow A 1 z j=0 := by rw [←show L=1 from p.tp];exact p.eq
  have ok (C : K) (hc : V (C*z 6)≤1) : FCorner.Bound V (translated true A (clearVec 1 C z)) := by
    have i : V (1*z 4)<1 := by rw [one_mul];exact u
    refine ⟨p.a0,?_,?_⟩
    · intro k
      fin_cases k
      · exact a.le
      · exact (map_one V).le
      · exact d.le
      · exact x.le
      · exact p.bound 2 (by decide) (by decide)
      · exact t.le
      · exact i.le
      · exact s.le
      · exact hc
      · exact p.bound 7 (by decide) (by decide)
      · exact b.le
      · exact g.le
      · exact r.le
    intro k
    fin_cases k
    · exact a
    · exact d
    · exact x
    · exact t
    · exact i
    · exact s
    · exact b
    · exact g
    · exact r
  by_cases hc : V (z 6)≤1
  · have e := ok 1 (by rwa [one_mul])
    have eq : clearVec 1 1 z=z := by
      funext j
      fin_cases j <;> simp [clearVec]
    rw [eq] at e
    exact FCorner.reject_finite (FCorner.finite_input A z f w q) e
  have c := lt_of_not_ge hc
  have nz := (map_ne_zero V).mp (zero_lt_one.trans c).ne'
  have sm : V (z 6)⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans c)).mpr c
  have v := ok 0 (by rw [zero_mul,map_zero];exact zero_le)
  obtain ⟨k,_,_,_⟩ := v.scale
  let B : V.valuationSubring := ⟨z 8,bb⟩
  let P : V.valuationSubring := ⟨(z 6)⁻¹,sm.le⟩
  have y : Leads k 0 (z 8) 7 :=
    ⟨B,by rw [pow_zero,one_mul],(ground_lift V B).symm.trans hb⟩
  have e : Leads k 0 (z 6)⁻¹ 0 :=
    ⟨P,by rw [pow_zero,one_mul],(ground_lift V P).symm.trans (ground_small V sm)⟩
  have m := (FCorner.polar_input A z f w q nz).project k y e (FCorner.det_exact A z f w q)
  exact k.null m.empty

#print axioms Chart.no_f_bound

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


