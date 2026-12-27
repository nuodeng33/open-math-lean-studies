import SecondPoleLinkPeakExtraTurnLimit
import SecondPoleLinkMiddleRange
import SecondPoleLinkPeakEightDepthActual
import SecondPoleLinkPeakEightCenters

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable {i : R →+* K} {j : Bool} {p : Point R} {A X U τ : K}
local notation "ρ" => IsLocalRing.residue R


/-- The second critical chart is read in the opposite order.
The same involution also places the active label in slot Q. -/
def orient (j : Bool) (w : Point R) : Point R :=
  if j then ⟨w.b,w.a,w.g,w.f,w.r,w.s,w.t,w.c,w.n,w.e,w.P,w.Q,w.L,w.d⟩
  else ⟨w.a,w.b,w.f,w.g,w.s,w.r,w.t,w.c,w.n,w.e,w.P,w.L,w.Q,w.d⟩

omit [CommRing R] in
theorem orient_twice (j : Bool) (w : Point R) : orient j (orient j w)=w := by
  cases j <;> rfl

theorem map_orient (i : R→+*S) (j : Bool) (w : Point R) :
    Point.map i (orient j w)=orient j (Point.map i w) := by
  cases j <;> rfl

def entries (i : R→+*K) (p : Point R) (A X U : K) : Fin 9→K :=
  ![i p.d,A,i p.a,i p.b,i p.f,i p.s,X,U,i p.e]

variable [IsLocalRing R]

structure Start (v : Valuation K Γ) (i : R→+*K) (j : Bool) (p : Point R) (A X U : K) : Prop where
  positive : 0<v (i p.d)
  small : v (i p.d)<1
  scale : v A<1
  a : v (i p.a)<1
  b : v (i p.b)<1
  f : v (i p.f)<1
  s : v (i p.s)<1
  x : v X<1
  u : v U<1
  e : v (i p.e)<1
  q : ρ p.Q≠0
  g : ρ p.g≠0
  t : ρ p.t≠0
  c : ρ p.c≠0
  column : v (i p.P)≤v A^2
  left : j=false → v A<v (i p.d)
  right : j=true → v (i p.P)=v A^2

structure Range (v : Valuation K Γ) (i : R→+*K) (p : Point R) (A X U τ : K) : Prop where
  nz : τ≠0
  small : v τ<1
  d : v (i p.d)≤v τ
  scale : v A≤v τ
  a : v (i p.a)≤v τ
  b : v (i p.b)≤v τ
  f : v (i p.f)≤v τ
  s : v (i p.s)≤v τ
  x : v X≤v τ
  u : v U≤v τ
  e : v (i p.e)≤v τ

theorem Start.low (h : Start v i j p A X U) (l : Fin 9) : v (entries i p A X U l)<1 := by
  fin_cases l
  · exact h.small
  · exact h.scale
  · exact h.a
  · exact h.b
  · exact h.f
  · exact h.s
  · exact h.x
  · exact h.u
  exact h.e

def motion (p : Point R) (r : Fin 9→R) (P : R) : Point R :=
  ⟨r 2,r 3,r 4,p.g,r 5,p.r,p.t,p.c,p.n,r 8,P,p.Q,p.L,r 0⟩

omit [IsLocalRing R] in
theorem track (n : τ≠0) (T P : R) (eT : i T=τ) (eP : i P=i p.P/τ^2)
    (r : Fin 9→R) (er : ∀ l, i (r l)=entries i p A X U l/τ) :
    Point.map i (bend j (motion p r P) T)=Point.map i (orient j p) ∧
    i (T*r 6)=X ∧ i (T*r 7)=U := by
  have a (l : Fin 9) : i (T*r l)=entries i p A X U l := by
    rw [map_mul,eT,er,mul_div_cancel₀ _ n]
  have b : i (T^2*P)=i p.P := by rw [map_mul,map_pow,eT,eP,mul_div_cancel₀ _ (pow_ne_zero _ n)]
  refine ⟨?_,a 6,a 7⟩
  rw [map_bend,map_orient]
  have aa (l : Fin 9) : i T*i (r l)=entries i p A X U l := by rw [←map_mul,a]
  have bb : i T^2*i P=i p.P := by rw [←map_pow,←map_mul,b]
  cases j <;> simp [bend,orient,Point.map,motion,aa,bb,entries]

#print axioms orient
#print axioms orient_twice
#print axioms map_orient
#print axioms entries
#print axioms Start
#print axioms Range
#print axioms Start.low
#print axioms motion
#print axioms track
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable [IsLocalRing R]
variable {i : R →+* K} {j : Bool} {p : Point R} {A X U τ : K}
local notation "ρ" => IsLocalRing.residue R

variable (h : Start v i j p A X U) (hi : Function.Injective i) (hv : ∀ x, (∃ z, i z=x) ↔ v x≤1)
include h hi hv

/-- The leading system selects an actual norm equality. The pivot can
be any of the nine original entries, including the extra column A. -/
theorem Start.balance [CharZero (IsLocalRing.ResidueField R)]
    (run : ∀ τ, Range v i p A X U τ →
      Errors v (v τ) j (Point.map i (orient j p)) X U) :
    j=true ∧ v A=v (i p.d) := by
  let u := entries i p A X U
  have live : ∃ k, u k≠0 := ⟨0,v.pos_iff.mp h.positive⟩
  obtain ⟨τ,r,n,er,⟨k,hk⟩,m,⟨l,el⟩⟩ := select_column v i hi hv u live
  have sm : v τ<1 := el.trans_lt (h.low l)
  have wt : Range v i p A X U τ :=
    ⟨n,sm,m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8⟩
  have pos := v.pos_iff.mpr n
  obtain ⟨T,eT⟩ := (hv _).mpr sm.le
  have bound : v (i p.P/τ^2)≤1 := by
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos pos _)]
    exact h.column.trans (pow_le_pow_left₀ zero_le wt.scale _)
  obtain ⟨P,eP⟩ := (hv _).mpr bound
  obtain ⟨z,xxx,uuu⟩ := track (j:=j) n T P eT eP r er
  have info := run τ wt
  rw [←z,←xxx,←uuu,←eT] at info
  have core := limits v i ρ (strict_zero v i hi hv) (by rwa [eT]) (by rwa [eT])
    j (motion p r P) (r 6) (r 7) info
  obtain ⟨force,empty⟩ := obstruction core h.q h.g h.t h.c
  change (if j then ρ P*(ρ p.g)^2 else 0)=ρ p.Q*(ρ (r 0))^2 at force
  change ρ (r 0)=0 → ρ (r 2)=0 ∧ ρ (r 3)=0 ∧ ρ (r 4)=0 ∧
    ρ (r 5)=0 ∧ ρ (r 8)=0 ∧ ρ (r 6)=0 ∧ ρ (r 7)=0 at empty
  have dg : ρ (r 0)≠0 := by
    intro d
    obtain ⟨a,b,f,s,e,x,y⟩ := empty d
    have t : ρ (r 1)=0 := by
      apply strict_zero v i hi hv
      rw [er,map_div₀,div_lt_one₀ pos]
      change v A<v τ
      rcases wt.scale.lt_or_eq with v0|v0
      · exact v0
      have jj : j=true := by
        cases eq : j
        · exact False.elim ((h.left eq).not_ge (wt.d.trans_eq v0.symm))
        rfl
      have nz : ρ P≠0 := by
        rw [residue_unit v i hi hv,eP,map_div₀,map_pow,h.right jj,v0,div_self (pow_pos pos 2).ne']
      rw [jj,d] at force
      simp [nz,h.g] at force
    apply hk
    fin_cases k
    · exact d
    · exact t
    · exact a
    · exact b
    · exact f
    · exact s
    · exact x
    · exact y
    exact e
  have eq : v (i p.d)=v τ := by
    have y := (residue_unit v i hi hv _).mp dg
    rw [er,map_div₀,div_eq_iff pos.ne',one_mul] at y
    exact y
  have nz := mul_ne_zero h.q (pow_ne_zero 2 dg)
  have r₀ : (if j then ρ P*(ρ p.g)^2 else 0)≠0 := fun e=>nz (force.symm.trans e)
  have jj : j=true := by
    cases u : j
    · simp [u] at r₀
    rfl
  have np : ρ P≠0 := by
    intro bad
    simp [jj,bad] at r₀
  have pv := (residue_unit v i hi hv _).mp np
  rw [eP,map_div₀,map_pow,h.right jj,div_eq_iff (pow_pos pos 2).ne',one_mul] at pv
  refine ⟨jj,?_⟩
  rw [eq]
  exact wt.scale.lt_or_eq.resolve_left fun lt=>(pow_lt_pow_left₀ lt zero_le (by decide : 2≠0)).ne pv

#print axioms Start.balance
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightTurnChart1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnChart2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnChart3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightTurnChart4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightTurnChart5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightTurnChart6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightTurnChart7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightTurnChart8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightTurnChart9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


open SecondPole.Sector SecondPole.Sector.Turn
local notation "μ" => secondOriginalEvenRow.c/secondOriginalEvenRow.t^2
local notation "X₀" => μ*secondOriginalEvenRow.x
local notation "U₀" => μ^2*secondOriginalEvenRow.u
local notation "H₀" => secondFiniteActualH.snd
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
variable {t c D : secondDVR q}


structure TurnChart (d : OcticFrame q) (t c D : secondDVR q) : Prop where
  valid : d.Valid μ μ
  face : d.MiddleFace
  ht : ι t=μ^2*(Z).t
  hc : ι c=μ^3*(Z).c
  hd : ι D=μ*(Z).d
  tn : ρ t≠0
  cn : ρ c≠0
  dz : ρ D=0

theorem turn_small (a : secondDVR q) (z : ρ a=0) : ν (ι a)<1 := by
  have hh := (second_scalar_local_iff q (ι a)).mp ⟨a,rfl⟩
  exact hh.lt_of_ne fun e=>
    (residue_unit ν ι (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q) a).mpr e z

theorem turn_chart_exists (k : secondMiddlePoint q) :
    ∃ (d : OcticFrame q) (t c D : secondDVR q), TurnChart d t c D := by
  obtain ⟨h,⟨p,ep,rp⟩,⟨d,v,s⟩⟩ := k
  change EightMiddle ν (Z).a (Z).d (Z).f (Z).t (Z).c (Z).s at h
  have nt := (ν).pos_iff.mp (zero_lt_one.trans h.large.1)
  have nc := (ν).pos_iff.mp (zero_lt_one.trans (h.large.1.trans h.large.2))
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, ι a=x) ↔ ν x≤1 := second_scalar_local_iff q
  change ι p=(Z).t^3/(Z).c^2 at ep
  change ρ p= -4/3 at rp
  have tp : ν (ι p)=1 := (residue_unit ν ι hi hv _).mp (by rw [rp];norm_num)
  have vt : ν (μ^2*(Z).t)=1 := by
    rw [show μ^2*(Z).t=(ι p)⁻¹ by rw [ep];field_simp,map_inv₀,tp,inv_one]
  have vc : ν (μ^3*(Z).c)=1 := by
    rw [show μ^3*(Z).c=(μ^2*(Z).t)^2 by field_simp,map_pow,vt,one_pow]
  have vd : ν (μ*(Z).d)<1 := by
    rw [map_mul]
    exact (h.major («μ»:=μ) (Or.inr rfl)).2.1
  obtain ⟨t,et⟩ := (hv _).mpr vt.le
  obtain ⟨c,ec⟩ := (hv _).mpr vc.le
  obtain ⟨D,ed⟩ := (hv _).mpr vd.le
  exact ⟨d,t,c,D,v,s,et,ec,ed,(residue_unit ν ι hi hv _).mpr (by rwa [et]),
    (residue_unit ν ι hi hv _).mpr (by rwa [ec]),strict_zero ν ι hi hv _ (by rwa [ed])⟩

variable (k : TurnChart d t c D)
include k

theorem TurnChart.n : ρ (d.b 5)≠0 := by
  obtain ⟨_,_,_,_,a|b⟩ := k.face
  · obtain ⟨q0,_,_,_,g,_,z⟩ := a
    change d.odd 5≠0
    rw [z]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) q0) g) (by norm_num)
  obtain ⟨q0,_,_,_,g,_,z⟩ := b
  change d.odd 5≠0
  rw [z]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) q0) g) (by norm_num)

theorem TurnChart.fixed : ν (H₀/(d.A*d.B))=1 := by
  have a : ρ (d.a 0)=0 := k.face.1
  rw [←k.valid.recover.1]
  apply (residue_unit ν ι (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q) _).mp
  rw [OcticFrame.topH,map_add,map_mul,map_mul,a,mul_zero,zero_mul,zero_add]
  exact k.n

theorem TurnChart.xsmall : ν X₀<1 := by
  have z := turn_small (d.b 6) k.face.2.2.1
  rw [k.valid.recover.2.2,show μ*(Z).x*H₀/(d.A*d.B)=X₀*(H₀/(d.A*d.B)) by ring,
    map_mul,k.fixed,mul_one] at z
  exact z

theorem TurnChart.jsmall : ν (μ*secondFiniteActualH1.snd/(d.A*d.B))<1 := by
  obtain ⟨J,e,z⟩ := k.valid.slope
  have a : ρ (d.a 0)=0 := k.face.1
  have b : ρ (d.b 0)=0 := k.face.2.1
  have y := turn_small J (by simp [z,a,b])
  rw [e] at y
  have u := turn_small D k.dz
  rw [k.hd] at u
  rw [show μ*secondFiniteActualH1.snd/(d.A*d.B)=
      μ*secondOcticSlope/(d.A*d.B)-μ*(Z).d*(H₀/(d.A*d.B)) by unfold secondOcticSlope;ring]
  exact (ν).map_sub_lt y (by rw [map_mul,k.fixed,mul_one];exact u)

#print axioms TurnChart
#print axioms turn_small
#print axioms turn_chart_exists
#print axioms TurnChart.n
#print axioms TurnChart.fixed
#print axioms TurnChart.xsmall
#print axioms TurnChart.jsmall

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightTurnStart1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnStart2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnStart3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightTurnStart4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightTurnStart5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightTurnStart6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightTurnStart7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightTurnStart8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightTurnStart9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


open SecondPole.Sector SecondPole.Sector.Turn
local notation "μ" => secondOriginalEvenRow.c/secondOriginalEvenRow.t^2
local notation "X₀" => μ*secondOriginalEvenRow.x
local notation "U₀" => μ^2*secondOriginalEvenRow.u
local notation "H₀" => secondFiniteActualH.snd
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
variable {t c D : secondDVR q}

variable (k : TurnChart d t c D)
include k


theorem TurnChart.usmall : ν U₀<1 := by
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, ι a=x) ↔ ν x≤1 := second_scalar_local_iff q
  obtain ⟨x,hx⟩ := (hv _).mpr k.xsmall.le
  have xz := strict_zero ν ι hi hv x (by rw [hx];exact k.xsmall)
  obtain ⟨u,v,e,r⟩ := projective ν ι hi hv U₀
  have uz : ρ u=0 := by
    rcases k.face.2.2.2.2 with a|b
    · have p := k.valid.integralB D k.hd t c x u v k.ht k.hc hx e
      have bz : ρ (d.b 3)=0 := k.face.2.2.2.1
      have z : ρ u*(3*ρ (d.b 1))=0 := by
        simpa [Point.map,OcticFrame.point,valueB0,xz,bz,k.dz] using p
      exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero (by norm_num) a.2.2.2.2.1)
    have p := k.valid.integralA D k.hd t c x u v k.ht k.hc hx e
    have z : ρ u*(3*ρ (d.a 1))=0 := by
      simpa [Point.map,OcticFrame.point,valueA0,xz,k.dz] using p
    exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero (by norm_num) b.2.2.2.2.1)
  rcases r with rfl|⟨rfl,_⟩
  · rw [map_one,one_mul] at e
    rw [←e]
    exact turn_small _ uz
  rw [map_one] at uz
  exact False.elim (one_ne_zero uz)

theorem TurnChart.leading : ν μ<ν (ι D) := by
  rw [k.hd,map_mul]
  exact lt_mul_of_one_lt_right ((ν).pos_iff.mpr k.valid.scale.nonzero) k.valid.scale.peak.1

theorem TurnChart.coef :
    ν (ι (d.b 3))=ν μ*ν d.A^2/ν d.B := by
  have h : ι (d.b 3)=μ*(-secondTrueY 29/8)*d.A^2/d.B := k.valid.lower 3
  rw [h,map_div₀,map_mul,map_mul,map_pow,second_exchanged_unit q,mul_one]

theorem TurnChart.start :
    ∃ j, Start ν ι j (orient j (d.point t c D)) d.A X₀ U₀ := by
  have a := turn_small (d.a 0) k.face.1
  have b := turn_small (d.b 0) k.face.2.1
  have e := turn_small (d.b 6) k.face.2.2.1
  have d₀ := turn_small D k.dz
  have pos : 0<ν (ι D) := zero_le.trans_lt k.leading
  have bp := (ν).pos_iff.mpr k.valid.nb
  rcases k.face.2.2.2.2 with left|right
  · obtain ⟨L,_,f,s,g,_⟩ := left
    have hu := k.valid.label.mp L
    have ha : ν d.A<ν (ι D) := by
      rw [←hu]
      exact (mul_le_of_le_one_right zero_le (secondAdic_trueParam_small q).le).trans_lt k.leading
    have p : ν (ι (d.b 3))≤ν d.A^2 := by
      rw [k.coef,div_le_iff₀ bp,mul_comm (ν μ)]
      exact mul_le_mul_of_nonneg_left k.valid.bQ zero_le
    exact ⟨false,pos,d₀,ha.trans d₀,a,b,turn_small _ f,turn_small _ s,k.xsmall,k.usmall,e,
      L,g,k.tn,k.cn,p,fun _=>ha,by intro j;cases j⟩
  obtain ⟨Q,_,f,s,g,_⟩ := right
  have unit := k.valid.linear.mp Q
  have p : ν (ι (d.b 3))=ν d.A^2 := by
    rw [k.coef,unit,mul_comm,mul_div_cancel_right₀ _ bp.ne']
  have low := turn_small (d.b 3) k.face.2.2.2.1
  rw [p] at low
  have short : ν d.A<1 := by
    by_contra! nh
    exact low.not_ge (one_le_pow₀ nh)
  exact ⟨true,pos,d₀,short,b,a,turn_small _ f,turn_small _ s,k.xsmall,k.usmall,e,
    Q,g,k.tn,k.cn,p.le,(by intro j;cases j),fun _=>p⟩

#print axioms TurnChart.usmall
#print axioms TurnChart.leading
#print axioms TurnChart.coef
#print axioms TurnChart.start

end
end MultiplicationBudget.BReflection.Semilinear
