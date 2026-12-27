import SecondPoleLinkPeakEightProjection

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 460000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

variable {R : Type} [CommRing R] [IsLocalRing R]
    {t c s r A B : K}
    (i : R→+*K) (hi : Function.Injective i) (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

theorem disturb_sample (a b h : K) :
    disturb (sample x μ t c s r A B) a b h=
      sample x μ (a*t) (b*c) (h*s) (h*r) A B := by
  simp only [disturb,sample]
  congr 1 <;> ring

theorem Radius.move (k : Radius v μ (v A) (v B) x t c s r)
    {a b h : K} (ha : v a=1) (hb : v b=1) (hm : v h=1) :
    Radius v μ (v A) (v B) x (a*t) (b*c) (h*s) (h*r) := by
  refine ⟨k.cond,k.num,k.label,k.a,k.b,k.f,k.g,⟨?_⟩,⟨?_⟩,k.e,k.d,?_,?_⟩
  · rw [mul_left_comm _ h,map_mul,hm,one_mul]
    exact k.s.le
  · rw [mul_left_comm _ h,map_mul,hm,one_mul]
    exact k.r.le
  · rw [mul_left_comm _ a,map_mul,ha,one_mul]
    exact k.t
  rw [mul_left_comm _ b,map_mul,hb,one_mul]
  exact k.c

theorem Radius.band (k : Radius v μ (v A) (v B) x t c s r)
    (h : Scale v μ δ I J) (ai : v A≤I) (bj : v B≤J) : Band v μ δ I J t c s r :=
  h.band k.t k.c (k.s.le.trans ai) (k.r.le.trans bj)

structure PoleSystem {D : Type} [CommRing D] (w : Point D) (p q e : D) : Prop where
  r4 : (projected4 w).atPole false p q e=0
  r5 : (projected5 w).atPole false p q e=0
  r6 : (projected6 w).atPole false p q e=0
  r7 : (projected7 w).atPole false p q e=0
  r8 : (projected8 w).atPole true p q e=0
  r9 : (projected9 w).atPole true p q e=0
  r10 : (projected10 w).atPole true p q e=0

#print axioms disturb_sample
#print axioms Radius.move
#print axioms Radius.band
#print axioms PoleSystem
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 460000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

variable {R : Type} [CommRing R] [IsLocalRing R]
    {t c s r A B : K}
    (i : R→+*K) (hi : Function.Injective i) (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem pole_specialize [CharZero K] (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (ai : v A≤I) (bj : v B≤J) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (w : Point R) (ew : Point.map i w=sample x μ t c s r A B)
    (p q e : R) (hp : i p≠0) (hq : i q≠0) (he : i e≠0)
    (d : Lower Y T V W P L O ((i p*i q)⁻¹*t) ((i e*i p^2*i q)⁻¹*c)
      ((i q)⁻¹*s) ((i q)⁻¹*r)) : PoleSystem (Point.map ρ w) (ρ p) (ρ q) (ρ e) := by
  constructor
  · rw [←projected4_map]
    refine Slice.specialize v i hi hv k.num (poleSlice4 V W P O t c s r) _
      (μ^4*27/(A*B)) false _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected4_map,ew,projected4_eval,disturb_sample,poleSlice4_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe4 ha hb m ab l h (m.band h.scale ai bj)
    rw [poleSlice4_eval]
    exact d.fourth
  · rw [←projected5_map]
    refine Slice.specialize v i hi hv k.num (poleSlice5 V W P L O t c s) _
      (μ^5*3/A) false _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected5_map,ew,projected5_eval,disturb_sample,poleSlice5_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe5 ha hb m ab bj l h (m.band h.scale ai bj)
    rw [poleSlice5_eval]
    exact d.fifth
  · rw [←projected6_map]
    refine Slice.specialize v i hi hv k.num (poleSlice6 T V W P L O t c s r) _
      (μ^5*3/B) false _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected6_map,ew,projected6_eval,disturb_sample,poleSlice6_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe6 ha hb m ab ai l h (m.band h.scale ai bj)
    rw [poleSlice6_eval]
    exact d.sixth
  · rw [←projected7_map]
    refine Slice.specialize v i hi hv k.num (poleSlice7 Y T V W P L O t c s r) _
      (μ^5*18/(A*B)) false _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected7_map,ew,projected7_eval,disturb_sample,poleSlice7_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe7 ha hb m ab l h (m.band h.scale ai bj)
    rw [poleSlice7_eval]
    exact d.seventh
  · rw [←projected8_map]
    refine Slice.specialize v i hi hv k.num (poleSlice8 T V W P L O t c s) _
      (μ^6*3/A) true _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected8_map,ew,projected8_eval,disturb_sample,poleSlice8_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe8 ha hb m ab bj a l h (m.band h.scale ai bj)
    rw [poleSlice8_eval]
    exact d.eighth
  · rw [←projected9_map]
    refine Slice.specialize v i hi hv k.num (poleSlice9 T V W P L O t c s r) _
      (μ^6*9/B) true _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected9_map,ew,projected9_eval,disturb_sample,poleSlice9_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe9 ha hb m ab ai a l h (m.band h.scale ai bj)
    rw [poleSlice9_eval]
    exact d.ninth
  · rw [←projected10_map]
    refine Slice.specialize v i hi hv k.num (poleSlice10 T V W P L O t c s r) _
      (μ^6*6/(A*B)) true _ _ _ hp hq he ?_ ?_
    · intro u y z hu hy hz
      rw [projected10_map,ew,projected10_eval,disturb_sample,poleSlice10_eval,div_mul_eq_mul_div,mul_assoc]
      have m := k.move hu hy hz
      exact observe10 ha hb m ab a l h (m.band h.scale ai bj)
    rw [poleSlice10_eval]
    exact d.tenth

#print axioms pole_specialize
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
