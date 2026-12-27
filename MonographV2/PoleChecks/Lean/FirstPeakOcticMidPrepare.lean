import FirstPeakOcticMiddleBridge
import FirstPeakOcticForceEstimate
import FirstPeakOcticMidSharp
import FirstPeakOcticJetDepthFace

/-! Both uses of the intermediate scale are invariant in the original source field. Their products with the odd coefficients therefore cannot have the physical cubic norm. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail
open MF25.ReflectionSixthPacket.Chart
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

def legs (v : Valuation K Γ) (y : K[X]) (w : RowInput K) (μ : K) :=
  max (v (Force.oddHead y w)) (max (v (μ*w.g)) (v (μ*(w.c/w.t^2)*w.r)))

variable [CharZero K] [Algebra PencilField K] {ρ μ : K}
    {q : FirstPlaces} {σ : FirstEmb K}

theorem separate_legs (hs : supports v q σ) (hq : retainedAway q)
    (h : Passage v (original K σ) ρ) (hd : (Peak.inputAt (original K σ) ρ).d=1)
    (hm : let w := Peak.inputAt (original K σ) ρ
          μ=w.t/w.c ∨ μ=w.c/w.t^2) :
    legs v (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ) μ≠v ρ^3 := by
  let w := Peak.inputAt (original K σ) ρ
  let y := targetAt (original K σ) ρ
  let φ := firstMap σ
  obtain ⟨_,b,d,_,g,_,t,c,_,r,_⟩ := source_signed
  have e : ρ^4*φ sourceRows.d=1 := (source_grade σ ρ 2).symm.trans hd
  have z : φ sourceRows.d=(ρ^4)⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
  have ii : (φ sourceRows.d)⁻¹=ρ^4 := inv_eq_of_mul_eq_one_left e
  have hb : w.b=ρ^3*φ sourceRows.b := source_grade σ ρ 1
  have hy : y.coeff 29=ρ^3*φ sourceLabel := by
    have t : y.coeff 29=ρ^3*target K dst₁ 29 := h.coefficient 29
    rw [t,←label_image σ]
    rfl
  have hg : w.g=ρ^7*φ sourceRows.G := source_grade σ ρ 4
  have hr : w.r=ρ^11*φ sourceRows.r := source_grade σ ρ 10
  have ht : w.t=ρ^8*φ sourceRows.t := source_grade σ ρ 6
  have hc : w.c=ρ^12*φ sourceRows.c := source_grade σ ρ 8
  let ξ := sourceRows.d*sourceRows.c/sourceRows.t^2
  have sx : fractionSign P31 ξ=ξ := by unfold ξ;rw [map_div₀,map_mul,map_pow,d,c,t]
  have ex : w.c/w.t^2=φ ξ := by
    unfold ξ
    rw [hc,ht,map_div₀,map_mul,map_pow,z,mul_pow]
    simp only [div_eq_mul_inv,mul_inv]
    have a : ρ^12*((ρ^8)^2)⁻¹=(ρ^4)⁻¹ := by field_simp [h.nz]
    linear_combination (φ sourceRows.c*((φ sourceRows.t)^2)⁻¹)*a
  obtain ⟨k,hk,hk'⟩ : ∃ k, μ=φ k ∧ fractionSign P31 k=k := by
    change μ=w.t/w.c ∨ μ=w.c/w.t^2 at hm
    rcases hm with q0|q0
    · refine ⟨sourceRows.d*sourceRows.t/sourceRows.c,?_,?_⟩
      · rw [q0,ht,hc,map_div₀,map_mul,z]
        simp only [div_eq_mul_inv,mul_inv]
        have a : ρ^8*(ρ^12)⁻¹=(ρ^4)⁻¹ := by field_simp [h.nz]
        linear_combination (φ sourceRows.t*(φ sourceRows.c)⁻¹)*a
      rw [map_div₀,map_mul,d,t,c]
    exact ⟨ξ,q0.trans ex,sx⟩
  have avoid (a : PencilSource) (s : fractionSign P31 a= -a)
      {u : K} (f : u=ρ^3*φ a) : v u≠v ρ^3 := by
    rw [f,map_mul,map_pow]
    intro j
    have k := mul_left_cancel₀ (pow_ne_zero 3 (v.ne_zero_iff.mpr h.nz))
      (j.trans (mul_one _).symm)
    exact (small_source hs hq s (show firstMap σ a=φ a from rfl) k.le).ne k
  have eb : v (Force.oddHead y w)≠v ρ^3 := by
    apply avoid (sourceRows.b-3*sourceLabel/8) (by
      rw [map_sub,map_div₀,map_mul,b,source_label_sign,map_ofNat,map_ofNat]
      ring)
    rw [Force.oddHead,hb,hy,map_sub,map_div₀,map_mul,map_ofNat,map_ofNat]
    ring
  have eg : v (μ*w.g)≠v ρ^3 := by
    apply avoid (k*sourceRows.d⁻¹*sourceRows.G)
      (by rw [map_mul,map_mul,map_inv₀,d,hk',g,mul_neg])
    rw [hk,hg,map_mul,map_mul,map_inv₀,ii]
    ring
  have er : v (μ*(w.c/w.t^2)*w.r)≠v ρ^3 := by
    apply avoid (k*ξ*(sourceRows.d⁻¹)^2*sourceRows.r)
      (by rw [map_mul,map_mul,map_mul,map_pow,map_inv₀,d,hk',sx,r,mul_neg])
    rw [hk,ex,hr,map_mul,map_mul,map_mul,map_pow,map_inv₀,ii]
    ring
  have both {a b c : Γ} (u : a≠c) (v : b≠c) : max a b≠c := by
    rcases le_total a b with p|p
    · rwa [max_eq_right p]
    rwa [max_eq_left p]
  exact both eb (both eg er)

#print axioms separate_legs
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! On the strict intermediate sector the two reciprocal ratios have a common nonzero maximum. Choose it with the prescribed tie rule in the original field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Jet.QuarticPole

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K} {w : RowInput K}
    {y : K[X]} {o : K}

structure Ratios (A : ValuationSubring K) (w : RowInput K) (s : PairScale K) : Prop where
  small : A.valuation s.m<1
  mn : s.m≠0
  pm : A.valuation s.p≤1
  qm : A.valuation s.q≤1
  pn : s.p≠0
  qn : s.q≠0
  use : s.m=w.t/w.c ∨ s.m=w.c/w.t^2
  eq : s.q*s.m=w.c/w.t^2
  t : w.t=1/(s.p*s.q*s.m^2)
  c : w.c=1/(s.p^2*s.q*s.m^3)
  readp : red A s.p=Critical.firstRatio A w
  readq : red A s.q=Critical.secondRatio A w
  unit : red A s.q=1 → s.q=1

omit [CharZero K] in
theorem ratios (ht : 1<A.valuation w.t) (m : Middle A w) :
    ∃ s, Ratios A w s := by
  let v := A.valuation
  have tp := zero_lt_one.trans ht
  have tn := v.pos_iff.mp tp
  have e : v w.t<v w.c := by
    have z : 1<v (w.t⁻¹*w.c) := m.1
    rwa [←div_eq_inv_mul,map_div₀,one_lt_div₀ tp] at z
  have cn := v.pos_iff.mp (tp.trans e)
  have t : v w.c<v w.t^2 := by
    have z : v ((w.t⁻¹)^2*w.c)<1 := m.2
    rw [←inv_pow,←div_eq_inv_mul,map_div₀,div_lt_one₀ (v.pos_iff.mpr (pow_ne_zero _ tn)),map_pow] at z
    exact z
  let π := w.t/w.c
  let δ := w.c/w.t^2
  let μ := if v π≤v δ then δ else π
  have pn := div_ne_zero tn cn
  have dn := div_ne_zero cn (pow_ne_zero 2 tn)
  obtain ⟨n,k,j,p,q⟩ := Critical.actual_ratios w e t
  change μ≠0 at n
  change v μ<1 at k
  change v μ=max (v π) (v δ) at j
  have u : μ=π ∨ μ=δ := by unfold μ;split <;> simp
  refine ⟨⟨μ,π/μ,δ/μ⟩,k,n,?_,?_,div_ne_zero pn n,div_ne_zero dn n,u,
    div_mul_cancel₀ _ n,?_,?_,p,q,?_⟩
  · change v (π/μ)≤1
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr n),j];exact le_max_left _ _
  · change v (δ/μ)≤1
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr n),j];exact le_max_right _ _
  · change w.t=1/(π/μ*(δ/μ)*μ^2)
    unfold π δ
    field_simp
  · change w.c=1/((π/μ)^2*(δ/μ)*μ^3)
    unfold π δ
    field_simp
  intro e0
  change red A (δ/μ)=1 at e0
  change δ/μ=1
  rcases le_or_gt (v π) (v δ) with h|h
  · rw [show μ=δ from ite_eq_left h,div_self dn]
  rw [show μ=π from ite_eq_right h.not_ge] at e0
  have sl : v (δ/π)<1 := by rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr pn)];exact h
  exact False.elim (zero_ne_one (((reads.of_lt sl).2).symm.trans e0))

#print axioms ratios
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! The measured ratios of an original retained octic prime satisfy every input hypothesis of the two-direction projection, including separation in the original sign field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Jet.QuarticPole
open Jet.InverseX (η)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K}
    {ρ o : K} {s : PairScale K}

theorem prepare (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hq : retainedAway q) (e : Eighth A (original K σ) ρ)
    (g : Growth A (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ) o)
    (t : Ratios A (Peak.inputAt (original K σ) ρ) s) :
    ∃ k, Profile A (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ)
      ρ (parameter K) s k := by
  let y := targetAt (original K σ) ρ
  let w := Peak.inputAt (original K σ) ρ
  let x := raw y w
  let L := parameter K
  let v := A.valuation
  let U := triple v s.m s.q (x 1) (x 3) (x 9)
  let V := triple v s.m s.q (x 2) (x 4) (x 10)
  let D := max (v (x 13)) (v (s.m*x 42))
  have h := e.passage
  have wt := Force.original_powers hc h
  have m := h.model hc
  have l : v (y.coeff 29)=v ρ^3*v L := Direction.odd_value h hc 29 (by decide)
  have n : v (x 13)=v ρ^5*v L := by
    have k : v (x 13)=v (y.coeff 29)*v ρ^2 := wt.lower
    rw [k,l,show v ρ^5=v ρ^3*v ρ^2 from pow_add _ 3 2]
    ac_rfl
  have pow : s.q*s.m^2=s.m*(w.c/w.t^2) := by
    rw [←show s.q*s.m=w.c/w.t^2 from t.eq,sq];ring
  have leg : V≠v ρ^3 := by
    have a := separate_legs hs hq h e.d t.use
    change max (v (Force.oddHead y w)) (max (v (s.m*w.g)) (v (s.q*s.m^2*w.r)))≠_
    rw [pow];exact a
  have eight : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have small (i : Fin 31) : v (3*y.coeff i.val/8)<1 := by
    rw [map_div₀,map_mul,three,eight,one_mul,div_one]
    exact m.small i
  have a0 : v (x 1)<1 := v.map_sub_lt e.a (small 30)
  have b0 : v (x 2)<1 := v.map_sub_lt e.b (small 29)
  have z : w.c/w.t^2=(w.t⁻¹)^2*w.c := by rw [←inv_pow,div_eq_inv_mul]
  have U1 : U<1 := by
    apply max_lt a0
    apply max_lt (Six.small_times v t.small e.f.le)
    change v (s.q*s.m^2*w.s)<1
    rw [pow,z,mul_assoc]
    exact Six.small_times v t.small g.product.le
  have V1 : V<1 := by
    apply max_lt b0
    apply max_lt (Six.small_times v t.small e.g.le)
    change v (s.q*s.m^2*w.r)<1
    rw [pow,z,mul_assoc]
    exact Six.small_times v t.small (g.effect.trans g.active.small.le)
  have e0 : v (entry y w)<1 := g.odd.trans g.active.small
  have p11 : entry y w=η y w/3 := (Jet.Depth.slots (w:=w) m.center rfl rfl).p11
  rw [p11,map_div₀,three,div_one] at e0
  have D1 : D<1 := max_lt
    (n.trans_lt ((mul_le_of_le_one_right zero_le hc.small.le).trans_lt
      (pow_lt_one₀ zero_le h.small (by decide)))) (Six.small_times v t.small e0.le)
  let k : Reserve A.ValueGroup :=
    ⟨v ρ,v L,v s.m,U,V,D,v.pos_iff.mpr h.nz,v.pos_iff.mpr (parameter_ne K),
      v.pos_iff.mpr t.mn,h.small,hc.small,t.small,U1,V1,D1,leg,n.symm.trans_le (le_max_left _ _)⟩
  have qv : v (forceQ x)=v ρ^6 := Critical.size_target hc h
  have zv : v (-(x 11)^3/512)=v ρ^6 := by
    have u : v 512=1 := by simpa using hc.integer_unit 512 (by decide)
    have j : v (x 11)=v ρ^2 := by
      have r := wt.labels 30
      norm_num at r
      exact r
    rw [map_div₀,v.map_neg,map_pow,j,u,div_one,←pow_mul]
  have lv : v (-(x 12)/8)=k.W := by
    rw [map_div₀,v.map_neg,eight,div_one];exact l
  exact ⟨k,⟨rfl,t.pm,t.qm,t.pn,t.qn,t.t,t.c,rfl,rfl,rfl,n,qv,zv,lv⟩,
    m,e.d,wt,l,rfl,rfl⟩

#print axioms prepare
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
