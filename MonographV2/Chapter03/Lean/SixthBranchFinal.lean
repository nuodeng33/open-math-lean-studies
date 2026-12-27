import SixthBranchQuotients
import SixthBranchPairs
import SixthPacketOrdered
import SixthBranchCells
import SixthBranchObstacle

/-! Center preservation and injection of the cleared sheets in the
original ordered fiber. The eleven positive-order columns are handled
automatically; the cleared constant is decoded before evaluating any
of the original rows. -/
namespace MF25.ReflectionSixthPacket.Chart.Branches
open MultiplicationBudget PowerSeries Lift
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
variable {K E Γ : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    [LinearOrderedCommGroupWithZero Γ]
    (d : Branches K) (ι : K⟦X⟧ →+* E) (ν : Valuation E Γ) (y : AffineB.Labels E)

def PositivePlace := ∀ z : K⟦X⟧, constantCoeff z=0 → ν (ι z)<1

omit [CharZero K] [CharZero E] in
theorem positivePlace_of_integral (hint : ∀ z, ν (ι z)≤1) (hx : ν (ι X)<1) :
    PositivePlace ι ν := by
  intro z hz
  obtain ⟨t,rfl⟩ := X_dvd_iff.mpr hz
  rw [map_mul,map_mul]
  exact (mul_le_mul_of_nonneg_left (hint t) zero_le).trans_lt
    (by rw [mul_one];exact hx)

def CenteredSeries := ∀ i, Charts.Vanishes (d.row i)

theorem centered_packet (s : Charts K) (v : K) (hv : v≠0) (U : Fin 4 → K⟦X⟧) :
    (s.packet v hv U).CenteredSeries := fun i => s.centered U i

omit [CharZero K] [CharZero E] in
theorem evaluated_center (tiny : PositivePlace ι ν) (base : d.CenteredSeries)
    (i : Fin 4) (z : K⟦X⟧) (hz : constantCoeff z=0) :
    center ν (ι z) (decode (d.coordinates ι i z)) := by
  have small (t : K⟦X⟧) (h : constantCoeff t=0) :
      ν (ι (t.subst z))<1 := tiny _ ((constant_substitute z t hz).trans h)
  obtain ⟨a,b,k,s,V,e,t,p,c,r,w⟩ := base i
  exact ⟨tiny _ hz,small _ a,small _ b,small _ k,small _ s,small _ V,
    small _ e,small _ t,small _ p,small _ c,small _ r,small _ w⟩

/-- The remaining source equations use the normalized sixth-row pivot
instead of a regularity requirement on the original constant. -/
def recovered (Y : Polynomial E) (h Z : E) (a : Normal E) : Normal E :=
  decode {a with u:=Constant.numerator Y h Z a}

theorem recovered_iff (Z h : E) (a : Normal E) (nz : Z≠0) (he : a.e≠0) :
    Genuine (NormalB.target y) (recover h Z (recovered (NormalB.target y) h Z a)) ↔
      Constant.normalizedEleven (NormalB.target y) h Z a := by
  let x := {a with u:=Constant.numerator (NormalB.target y) h Z a}
  have eq : x.u=Constant.numerator (NormalB.target y) h Z x := rfl
  exact (Constant.chart_iff (NormalB.target_top y) h Z x nz he).trans (and_iff_left eq)

def ReadsRows := ∀ s : SeriesSolutions d.T,
    let p := d.evaluate ι s
    Constant.normalizedEleven (NormalB.target y) (d.direction ι) p.1 p.2

variable [IsAlgClosed K]

def decodedPoint (hi : Function.Injective ι) (tiny : PositivePlace ι ν)
    (base : d.CenteredSeries) (hr : d.ReadsRows ι y)
    (s : SeriesSolutions d.T) : d.Points ι ν y := by
  have hn := d.point_nonzero s
  have hZ := mapped_ne ι hi hn
  have he := coordinate_ne ι hi s.2.property.1 hn (d.eOrder s.1)
  have hw := coordinate_ne ι hi s.2.property.1 hn (d.side_order s.1)
  have rel := (d.same_parameter ι hi _ _ s.2.property.1 hn).mpr s.2.property.2
  let p := d.evaluate ι s
  have g := (recovered_iff y p.1 (d.direction ι) p.2 hZ he).mpr (hr s)
  exact ⟨(p.1,recovered (NormalB.target y) (d.direction ι) p.1 p.2),hZ,he,hw,rel,hZ,he,hw,rel,
    d.evaluated_center ι ν tiny base _ _ s.2.property.1,g⟩

theorem decoded_injective (hi : Function.Injective ι) (tiny : PositivePlace ι ν)
    (base : d.CenteredSeries) (hr : d.ReadsRows ι y) :
    Function.Injective (d.decodedPoint ι ν y hi tiny base hr) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ eq
  have hZ : ι z.val=ι w.val := congrArg (fun p : d.Points ι ν y => p.val.1) eq
  have hw : ι ((d.row i).w.subst z.val)=ι ((d.row j).w.subst w.val) :=
    congrArg (fun p : d.Points ι ν y => p.val.2.w) eq
  have e := hi hZ
  rw [←e,d.orders i,d.orders j] at hw
  have hn : z.val≠0 := d.point_nonzero ⟨i,z⟩
  have ij := distinct_branch d.W d.unit d.distinct z.property.1 hn (hi hw)
  subst j
  have zw : z=w := Subtype.ext e
  subst w
  rfl

theorem exhaustive_from_injection (hi : Function.Injective ι) (tiny : PositivePlace ι ν)
    (base : d.CenteredSeries) (hr : d.ReadsRows ι y)
    (token : d.Points ι ν y → NormalizedPoints (1:K)) (separate : Function.Injective token) :
    Function.Bijective (d.decodedPoint ι ν y hi tiny base hr) := by
  classical
  obtain ⟨e⟩ := series_solutions d.v d.hv (fun i => (d.row i).w) (fun i => (d.row i).V)
    d.T d.side_order d.vOrder d.relation
  have inj := d.decoded_injective ι ν y hi tiny base hr
  let f := d.decodedPoint ι ν y hi tiny base hr
  have onto : Function.Surjective (token ∘ f ∘ e.symm) :=
    Finite.surjective_of_injective (separate.comp (inj.comp e.symm.injective))
  refine ⟨inj,fun x => ?_⟩
  obtain ⟨a,ha⟩ := onto (token x)
  exact ⟨e.symm a,separate ha⟩

theorem ordered_from_injection [IsAlgClosed E] (hi : Function.Injective ι)
    (tiny : PositivePlace ι ν) (base : d.CenteredSeries) (hr : d.ReadsRows ι y)
    (token : d.Points ι ν y → NormalizedPoints (1:K)) (separate : Function.Injective token)
    (f : Polynomial E) (hf : f.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized f=NormalB.target y) (h29 : y 29=d.direction ι) :
    Nat.card (d.Points ι ν y)=36 ∧ Nat.card (OrderedCenter ν (y 29) f hf y hy he)=12 := by
  have hh := d.direction_ne ι hi
  have eq := (Equiv.ofBijective (d.decodedPoint ι ν y hi tiny base hr)
    (d.exhaustive_from_injection ι ν y hi tiny base hr token separate)).symm
  let A := physical (NormalB.target y) (center ν) (d.direction ι)
  have hc : ClosedUnderRotation A := physical_closed _ _ _ hh (center_closed ν)
  have ht := packet_from_series d.v d.hv (fun i => (d.row i).w) (fun i => (d.row i).V)
    d.T d.side_order d.vOrder d.relation A _ hh hc eq
  rw [h29,Nat.card_congr (orderedCenterEquiv ν _ hh f hf y hy he)]
  exact ht

#print axioms positivePlace_of_integral
#print axioms recovered_iff
#print axioms evaluated_center
#print axioms decoded_injective
#print axioms exhaustive_from_injection
#print axioms ordered_from_injection
end
end MF25.ReflectionSixthPacket.Chart.Branches

/-! Valued chart reduction. The test for completeness concerns membership
of the rescaled coordinates in the valuation ring and the row identities.
It does not presume power-series expressions for arbitrary physical roots. -/
namespace MF25.ReflectionSixthPacket.Chart.Branches
open MultiplicationBudget PowerSeries Lift RatJet RatJet.Sixth
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000
variable {K E Γ : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    [LinearOrderedCommGroupWithZero Γ]

def scaled (deep : Bool) (y δ Z : E) (a : Normal E) : Full E :=
  let m := if deep then 4 else 1
  let k := if deep then 7 else 1
  fun i =>
    match i.val with
    | 0 => (a.a-(if deep then 3*Z*y/8 else 0))/Z^m
    | 1 => a.b/Z^m
    | 2 => a.d/Z^2
    | 3 => a.s/Z^2
    | 4 => a.V/Z^4
    | 5 => a.e/Z^m
    | 6 => (a.t-(if deep then Z*y/16 else 0))/Z^m
    | 7 => a.p/Z^m
    | 8 => a.c/Z^3
    | 9 => a.r/Z^2
    | 10 => a.w/Z^k
    | _ => Z/δ

omit [CharZero E] in
theorem scale_identifies (deep : Bool) (y δ : E) (hd : δ≠0)
    {Z W : E} {a b : Normal E} (hz : Z≠0)
    (eq : scaled deep y δ Z a=scaled deep y δ W b) :
    Z=W ∧ {a with u:=0}={b with u:=0} := by
  have same : Z=W := (div_left_inj₀ hd).mp (show Z/δ=W/δ from congrFun eq 11)
  subst W
  let m := if deep then 4 else 1
  let k := if deep then 7 else 1
  have cx (n : ℕ) {c d : E} (h : c/Z^n=d/Z^n) : c=d := (div_left_inj₀ (pow_ne_zero n hz)).mp h
  have shift (c d r : E) (h : (c-r)/Z^m=(d-r)/Z^m) : c=d := sub_left_inj.mp (cx m h)
  refine ⟨rfl,Normal.ext ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_⟩
  · exact shift a.a b.a (if deep then 3*Z*y/8 else 0) (congrFun eq 0)
  · exact cx m (congrFun eq 1)
  · exact cx 2 (congrFun eq 2)
  · exact cx 4 (congrFun eq 4)
  · exact cx m (congrFun eq 5)
  · exact shift a.t b.t (if deep then Z*y/16 else 0) (congrFun eq 6)
  · exact cx 3 (congrFun eq 8)
  · exact cx 2 (congrFun eq 3)
  · exact cx 2 (congrFun eq 9)
  · exact cx m (congrFun eq 7)
  · exact cx k (congrFun eq 10)

variable {R : Type} [CommRing R]
    (d : Branches K) (ι : K⟦X⟧ →+* E) (ν : Valuation E Γ) (y : AffineB.Labels E)

def readScale (deep : Bool) (p : d.Points ι ν y) : Full E :=
  scaled deep (y 30) (ι (X^(if deep then 2 else 10))) p.val.1 p.val.2

omit [CharZero K] in
theorem readScale_injective (hi : Function.Injective ι) (deep : Bool) :
    Function.Injective (d.readScale ι ν y deep) := by
  rintro ⟨⟨Z,a⟩,hz,he,_,_,_,_,_,_,_,ha⟩ ⟨⟨W,b⟩,_,hb,_,_,_,_,_,_,_,hg⟩ eq
  have nd : ι (X^(if deep then 2 else 10))≠0 := mapped_ne ι hi (pow_ne_zero _ X_ne_zero)
  have hh := scale_identifies deep (y 30) _ nd (Z:=Z) (W:=W) (a:=a) (b:=b) hz eq
  obtain ⟨rfl,slots⟩ := hh
  have e := recovered_unique (NormalB.target_top y) (d.direction ι) Z hz he hb slots ha hg
  exact Subtype.ext (Prod.ext rfl e)

def InCharts (φ : R →+* E) (p q : System R) :=
  ∀ z : d.Points ι ν y,
    (∃ x : Zeros p, d.readScale ι ν y false z = φ ∘ x.val) ∨
    (∃ x : Zeros q, d.readScale ι ν y true z = φ ∘ x.val)

omit [CharZero K] in
theorem physical_injection (hi : Function.Injective ι) (φ : R →+* E) (p q : System R)
    (h : d.InCharts ι ν y φ p q) :
    Nonempty (d.Points ι ν y ↪ Zeros p ⊕ Zeros q) := by
  classical
  have exists_code (z : d.Points ι ν y) : ∃ x : Zeros p ⊕ Zeros q,
      Sum.elim (fun u => d.readScale ι ν y false z=φ ∘ u.val)
        (fun v => d.readScale ι ν y true z=φ ∘ v.val) x := by
    rcases h z with ⟨u,hu⟩|⟨v,hv⟩
    · exact ⟨Sum.inl u,hu⟩
    · exact ⟨Sum.inr v,hv⟩
  choose code good using exists_code
  refine ⟨⟨code,?_⟩⟩
  intro z w eq
  have h1 := good z
  have h2 := good w
  rw [eq] at h1
  cases h3 : code w with
  | inl u =>
    rw [h3] at h1 h2
    exact d.readScale_injective ι ν y hi false
      ((show d.readScale ι ν y false z=φ ∘ u.val from h1).trans
        (show d.readScale ι ν y false w=φ ∘ u.val from h2).symm)
  | inr u =>
    rw [h3] at h1 h2
    exact d.readScale_injective ι ν y hi true
      ((show d.readScale ι ν y true z=φ ∘ u.val from h1).trans
        (show d.readScale ι ν y true w=φ ∘ u.val from h2).symm)

variable {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {f : R →+* κ} {p q : System R} {b : ℕ → κ} {t : κ}

omit [CharZero K] in
theorem chart_upper (hi : Function.Injective ι) (φ : R →+* E)
    (inCharts : d.InCharts ι ν y φ p q)
    (reflect : ∀ r : R, f r≠0 → IsUnit r) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (first : Face f p First.table b 3 t) (deep : Face f q Deep.table b 15 t) :
    Finite (d.Points ι ν y) ∧ Nat.card (d.Points ι ν y)≤36 := by
  obtain ⟨fp,np⟩ := first.at_most (first_simple_table b hb) reflect
  obtain ⟨fq,nq⟩ := deep.at_most (deep_simple_table b hb) reflect
  obtain ⟨e⟩ := d.physical_injection ι ν y hi φ p q inCharts
  have bound := Nat.card_le_card_of_injective _ e.injective
  rw [Nat.card_sum] at bound
  exact ⟨Finite.of_injective _ e.injective,by omega⟩

variable [IsAlgClosed K]

theorem chart_exhaustion (hi : Function.Injective ι) (φ : R →+* E)
    (inCharts : d.InCharts ι ν y φ p q)
    (reflect : ∀ r : R, f r≠0 → IsUnit r) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (first : Face f p First.table b 3 t) (deep : Face f q Deep.table b 15 t)
    (tiny : PositivePlace ι ν) (base : d.CenteredSeries) (hr : d.ReadsRows ι y) :
    Function.Bijective (d.decodedPoint ι ν y hi tiny base hr) := by
  classical
  obtain ⟨fin,ub⟩ := d.chart_upper ι ν y hi φ inCharts reflect hb first deep
  obtain ⟨e⟩ := series_solutions d.v d.hv (fun i => (d.row i).w) (fun i => (d.row i).V)
    d.T d.side_order d.vOrder d.relation
  have size : Nat.card (SeriesSolutions d.T)=36 := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card]
    exact normalized_count _ one_ne_zero
  have inj := d.decoded_injective ι ν y hi tiny base hr
  have lb := Nat.card_le_card_of_injective _ inj
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨inj,by omega⟩

theorem ordered_from_charts [IsAlgClosed E] (hi : Function.Injective ι) (φ : R →+* E)
    (inCharts : d.InCharts ι ν y φ p q)
    (reflect : ∀ r : R, f r≠0 → IsUnit r) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (first : Face f p First.table b 3 t) (deep : Face f q Deep.table b 15 t)
    (tiny : PositivePlace ι ν) (base : d.CenteredSeries) (hr : d.ReadsRows ι y)
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y) (h29 : y 29=d.direction ι) :
    Nat.card (d.Points ι ν y)=36 ∧ Nat.card (OrderedCenter ν (y 29) F hf y hy he)=12 := by
  have hh := d.direction_ne ι hi
  let u := d.decodedPoint ι ν y hi tiny base hr
  have eq := (Equiv.ofBijective u
    (d.chart_exhaustion ι ν y hi φ inCharts reflect hb first deep tiny base hr)).symm
  let A := physical (NormalB.target y) (center ν) (d.direction ι)
  have hc : ClosedUnderRotation A := physical_closed _ _ _ hh (center_closed ν)
  have ht := packet_from_series d.v d.hv (fun i => (d.row i).w) (fun i => (d.row i).V)
    d.T d.side_order d.vOrder d.relation A _ hh hc eq
  rw [h29,Nat.card_congr (orderedCenterEquiv ν _ hh F hf y hy he)]
  exact ht

#print axioms scale_identifies
#print axioms physical_injection
#print axioms chart_upper
#print axioms chart_exhaustion
#print axioms ordered_from_charts
end
end MF25.ReflectionSixthPacket.Chart.Branches

/-! Derive the unit equation from the actual physical parameter.
The power of the new parameter is three in the ordinary chart and
fifteen in the translated chart. -/
namespace MF25.ReflectionSixthPacket.Lift
open Reduction PowerSeries Chart RatJet RatJet.Sixth
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
variable {K E R Γ : Type} [Field K] [Field E] [CommRing R]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {φ : R →+* E} {f : R →+* K}

theorem unit_relation {Z δ h v M N : E} (nz : Z≠0) (nd : δ≠0) (k n : ℕ)
    (balance : k+3=2*n+4) (root : δ^k*v^2=h^2)
    (r : h^2*Z^3=(Z^n*M)^2*(Z^4*N)) :
    (Z/δ)^k*M^2*N=v^2 := by
  have a : v^2*δ^k=Z^k*M^2*N := by
    apply mul_right_cancel₀ (pow_ne_zero 3 nz)
    calc
      v^2*δ^k*Z^3 = h^2*Z^3 := by rw [mul_comm (v^2),root]
      _ = _ := r
      _ = Z^(2*n+4)*M^2*N := by rw [pow_add,mul_comm 2 n,pow_mul]; ring
      _ = _ := by rw [←balance,pow_add];ring
  rw [div_pow]
  field_simp
  linear_combination -a

theorem unit_lift (red : Reduction ν φ f) {u v M N : E} {k : ℕ} (pos : 0<k)
    (v₁ : ν v=1) (m₁ : ν M=1) (n₁ : ν N=1) (h : u^k*M^2*N=v^2) :
    ∃ w : R, φ w=u ∧ f w≠0 := by
  have eq := congrArg ν h
  simp only [map_mul,map_pow,v₁,m₁,n₁,one_pow,mul_one] at eq
  have val : ν u=1 := (pow_eq_one_iff_of_nonneg zero_le pos.ne').mp eq
  obtain ⟨w,hw⟩ := red.lifts u val.le
  refine ⟨w,hw,?_⟩
  intro bad
  have low := (red.kernel w).mpr bad
  rw [hw,val] at low
  exact lt_irrefl _ low

def addUnit {A : Type} (x : Column A) (c : A) : Full A :=
  Fin.lastCases c x

theorem front_addUnit {A : Type} (x : Column A) (c : A) : front (addUnit x c)=x := by
  funext i
  simp [front,addUnit]

def rawVector (a : Normal E) : Column E :=
  ![a.a,a.b,a.d,a.s,a.V,a.e,a.t,a.p,a.c,a.r,a.w]

theorem scaled_first {y Z δ : E} {a : Normal E} {u : Column R} {c : R}
    (nz : Z≠0) (rep : Represents φ firstWeight (rawVector a) Z u) (unit : φ c=Z/δ) :
    Branches.scaled false y δ Z a = φ ∘ addUnit u c := by
  have e (i : Fin 11) : φ (u i)=(rawVector a i)/Z^(firstWeight i) := by
    rw [rep,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact unit.symm
  · rw [Function.comp_apply,addUnit,Fin.lastCases_castSucc,e]
    fin_cases i <;> simp [Branches.scaled,rawVector,firstWeight]

theorem scaled_deep {y Z δ : E} {a : Normal E} {u : Column R} {c : R}
    (nz : Z≠0) (rep : Represents φ secondWeight (translate y Z (rawVector a)) Z u)
    (unit : φ c=Z/δ) : Branches.scaled true y δ Z a = φ ∘ addUnit u c := by
  have e (i : Fin 11) : φ (u i)=translate y Z (rawVector a) i/Z^(secondWeight i) := by
    rw [rep,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact unit.symm
  · rw [Function.comp_apply,addUnit,Fin.lastCases_castSucc,e]
    fin_cases i <;> simp [Branches.scaled,rawVector,translate,secondWeight]

#print axioms unit_relation
#print axioms unit_lift
#print axioms scaled_first
#print axioms scaled_deep
end
end MF25.ReflectionSixthPacket.Lift
