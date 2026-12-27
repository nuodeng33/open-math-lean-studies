import FirstPeakThinEnd
import FirstPeakThinActual

/-! The signed values of the three top equations still use the same unknown multiplier. Its size is unrestricted. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
open Polynomial OrderedB BRowBridge Source
variable {A K F : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field K] [CharZero K] [Field F] [CharZero F]

def factorAt {B : Type} [CommRing B] (u v : B) (i : Fin 11) :=
  u^left i*v^right i
def launch {B : Type} [CommRing B] (u v : B) (x : ℕ → B) :=
  advance upperWeight lowerWeight u v x

theorem start {B : Type} [CommRing B] (u v : B) (x : ℕ → B) (h : x 0=1) :
    launch u v x 0=u*v := by
  rw [launch,advance,h,show upperWeight 0=1 from rfl,show lowerWeight 0=1 from rfl,
    pow_one,pow_one,mul_one]

variable (u v : A) (x : ℕ → A) (ψ : A →ₐ[ℚ] F) (inner : Bool)
    (hu : ψ u=0) (hv : Place ψ (!inner) v) (h : x 0=1)

include hu hv h in
theorem signal (i : Fin 11) :
    let w := launch u v x
    ∃ r : A, Calc.signedValue w i=w 0^Calc.oddOffset i*(factorAt u v i*r) ∧
      ψ r=value (ψ ∘ x) (part inner i) := by
  let a := left i
  let b := right i
  let r := lower upperWeight lowerWeight u v x a b (Calc.windows i)
  let w := launch u v x
  have z : w 0=u*v := start u v x h
  have nu : ¬IsUnit (w 0) := by
    intro e
    have m := (e.map ψ).ne_zero
    rw [z,map_mul,hu,zero_mul] at m
    exact m rfl
  obtain ⟨q,e⟩ := Calc.approximate w nu i
  have k : value w (Calc.windows i)=factorAt u v i*r :=
    decompose _ _ _ _ _ _ _ _ (supports i).1 (supports i).2
  have l : ψ r=value (ψ ∘ x) (part inner i) :=
    leading _ _ _ _ _ ψ a b true (!inner) hu hv _ (supports i).1 (supports i).2
  have j : a<6 := (range i).2.trans_lt (by decide)
  have n : b<6 := (range i).1.trans_lt j
  have f : w 0^6=factorAt u v i*(u^(6-a)*v^(6-b)) := by
    change w 0^6=u^a*v^b*(u^(6-a)*v^(6-b))
    rw [z,mul_pow,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le j.le,Nat.add_sub_of_le n.le]
  refine ⟨r+u^(6-a)*v^(6-b)*q,?_,?_⟩
  · rw [e,k,f];ring
  rw [map_add,l,map_mul,map_mul,map_pow,hu,zero_pow (by omega),zero_mul,zero_mul,add_zero]

structure Raw (y : ℕ → K) (t : K) (r : Fin 11 → K) : Prop where
  first : y 7=t*r 0
  third : r 2=t*(r 1-y 7/2)
  low : ∀ i : Fin 11, 3≤ i.val → i.val≤9 → r i=0
  last : y 12*t=1 → r 10=0

theorem scaled (a b : K) (y : ℕ → K) (t : K)
    (ha : a≠0) (hb : b≠0) (hy : y 0=1) (no : y 2≠0) (r : Fin 11 → K)
    (hz : ∀ i, Calc.signedValue (launch a b y) i=
      (launch a b y 0)^Calc.oddOffset i*(factorAt a b i*r i))
    (pair : Calc.Constraints (launch a b y) t ∧ Calc.Constraints (Calc.neg (launch a b y)) t) :
    Raw y (a*b*t) r := by
  let w := launch a b y
  let u := Calc.neg w
  let s := a*b
  let c := 2*w 2*w 0^3
  have wz : w 0=s := start a b y hy
  have wp : w 7=a^2*y 7 := by
    change a^2*b^0*y 7=a^2*y 7
    rw [pow_zero,mul_one]
  have we : w 12=y 12 := by
    change a^0*b^0*y 12=y 12
    rw [pow_zero,pow_zero,one_mul,one_mul]
  have wo : w 2=a^3*y 2 := by
    change a^3*b^0*y 2=a^3*y 2
    rw [pow_zero,mul_one]
  have sn : s≠0 := mul_ne_zero ha hb
  have cn : c≠0 := by
    unfold c
    rw [wz,wo]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ ha) no)) (pow_ne_zero _ sn)
  have pn : Calc.p.read u= -Calc.p.read w := by
    rw [(Calc.scalar_values u).1,(Calc.scalar_values w).1]
    simp [u,Calc.neg,Calc.plug]
  have en : Calc.e.read u=Calc.e.read w := by
    rw [(Calc.scalar_values u).2.2.2.2,(Calc.scalar_values w).2.2.2.2];rfl
  have ps : 2*Calc.p.read w=c*(a^3*b*y 7) := by
    rw [(Calc.scalar_values w).1]
    unfold c
    rw [wp,wz]
    unfold s
    ring
  have m : Calc.plug w (w 2)=w := by funext j;by_cases e : j=2 <;> simp [Calc.plug,e]
  have even (i : Fin 11) (hi : i.val=3 ∨ i.val=7) :
      factorAt a b i*r i=Calc.measure w i := by
    have e : Calc.signedValue w i=w 0^Calc.oddOffset i*(factorAt a b i*r i) := hz i
    rw [Calc.signedValue,ite_eq_left hi,Calc.oddOffset,ite_eq_left hi,pow_zero,one_mul,
      Calc.specialize,m] at e
    exact e.symm
  have odd (i : Fin 11) (hi : ¬(i.val=3 ∨ i.val=7)) :
      c*(factorAt a b i*r i)=Calc.measure w i-Calc.measure u i := by
    have e : Calc.signedValue w i=w 0^Calc.oddOffset i*(factorAt a b i*r i) := hz i
    rw [Calc.signedValue,ite_eq_right hi,Calc.oddOffset,ite_eq_right hi] at e
    have q := PolarLayer.slope_value (w 2) (Calc.free w i)
    rw [e,Calc.specialize,Calc.specialize,m] at q
    exact (mul_assoc _ _ _).trans q
  have yes : Calc.Constraints w t := pair.1
  have neg : Calc.Constraints u t := pair.2
  have kill (i : Fin 11) (left : Calc.measure w i=0) (right : Calc.measure u i=0) :
      r i=0 := by
    have nz : factorAt a b i≠0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    by_cases f : i.val=3 ∨ i.val=7
    · exact (even i f).trans left
    apply mul_left_cancel₀ cn
    rw [odd i f,left,right,sub_zero,mul_zero]
  constructor
  · have x0 := odd 0 (by decide)
    change c*(a^4*b^2*r 0)=_ at x0
    apply mul_left_cancel₀ (mul_ne_zero cn (mul_ne_zero (pow_ne_zero 3 ha) hb))
    linear_combination -ps+yes.product-neg.product+pn-t*x0
  · have x1 := odd 1 (by decide)
    have x2 := odd 2 (by decide)
    change c*(a^3*b^1*r 1)=_ at x1
    change c*(a^2*b^0*r 2)=_ at x2
    apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 ha))
    linear_combination x2-t*x1+yes.odd-neg.odd-t*ps/2+t*pn/2
  · intro i hi hk
    exact kill i (yes.low i hi hk) (neg.low i hi hk)
  intro l
  have ee : Calc.e.read w*t=1 := by
    rw [(Calc.scalar_values w).2.2.2.2,wz,we]
    unfold s
    linear_combination l
  exact kill 10 (yes.endrow ee) (neg.endrow (by rwa [en]))

include hu hv h in
theorem response (ι : A →ₐ[ℚ] K) (t : K) (a : ι u≠0) (b : ι v≠0) (y : ι (x 2)≠0)
    (pair : Calc.Constraints (ι ∘ launch u v x) t ∧
      Calc.Constraints (Calc.neg (ι ∘ launch u v x)) t) :
    ∃ r : Fin 11 → A, (∀ i, ψ (r i)=value (ψ ∘ x) (part inner i)) ∧
      Raw (ι ∘ x) (ι u*ι v*t) (ι ∘ r) := by
  choose r hr using signal u v x ψ inner hu hv h
  have up : ι ∘ launch u v x=launch (ι u) (ι v) (ι ∘ x) := by
    funext j
    simp only [Function.comp_apply,launch,advance,map_mul,map_pow]
  rw [up] at pair
  refine ⟨r,fun i => (hr i).2,scaled _ _ _ t a b (by rw [Function.comp_apply,h,map_one]) y _ ?_ pair⟩
  intro i
  rw [←up,←Calc.signed_map,(hr i).1,Function.comp_apply,Function.comp_apply,
    factorAt,factorAt,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow]

#print axioms signal
#print axioms scaled
#print axioms response
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support

/-! Only after the normalized numerator is a unit do we choose the inverse of the common multiplier. The last equation is then taken in that same residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra ℚ A] [CharZero (IsLocalRing.ResidueField A)]

open IsLocalRing MF25.ReflectionSixthPacket.Source

def replace {D : Type} (x : ℕ → D) (b : D) (i : ℕ) := if i=12 then b else x i

structure Solution (x : ℕ → A) (m : Bool) (t : K) : Prop where
  one : x 0=1
  fixed : x 1=1
  vis : Visible (residue A ∘ x)
  wide : m=false → residue A (x 6)≠0 ∨ residue A (x 9)≠0
  family : ∀ b : A, ∃ r : Fin 11 → A, (∀ i, residue A (r i)=
    value (residue A ∘ replace x b) (part m i)) ∧
    Raw (A.subtype ∘ replace x b) t (A.subtype ∘ r)

variable {x : ℕ → A} {m : Bool} {t : K}

theorem no_solution (s : Solution x m t) : False := by
  let ψ := residue A
  let ι := A.subtype
  let y := ψ ∘ x
  have same : replace x (x 12)=x := by funext i;by_cases e : i=12 <;> simp [replace,e]
  obtain ⟨r,h,z⟩ := s.family (x 12)
  rw [same] at h z
  let p := r 1-algebraMap ℚ A (1/2)*x 7
  have up : ι p=ι (r 1)-ι (x 7)/2 := by
    rw [show p=r 1-algebraMap ℚ A (1/2)*x 7 from rfl,map_sub,map_mul,
      show ι (algebraMap ℚ A (1/2))=algebraMap ℚ K (1/2) from (rat ι).commutes _,
      map_div₀,map_one,map_ofNat]
    ring
  have down : ψ p=ψ (r 1)-ψ (x 7)/2 := by
    rw [show p=r 1-algebraMap ℚ A (1/2)*x 7 from rfl,map_sub,map_mul,
      show ψ (algebraMap ℚ A (1/2))=algebraMap ℚ (ResidueField A) (1/2) from (rat ψ).commutes _,
      map_div₀,map_one,map_ofNat]
    ring
  have high : ι (r 2)=t*ι p := by rw [up];exact z.third
  have a : x 7*p=r 0*r 2 := by
    apply Subtype.ext
    change ι (x 7*p)=ι (r 0*r 2)
    have d : ι (x 7)=t*ι (r 0) := z.first
    rw [map_mul,map_mul,d,high]
    ring
  have first : ψ (x 7)*(ψ (r 1)-ψ (x 7)/2)=ψ (r 0)*ψ (r 2) := by
    rw [←down,←map_mul,a,map_mul]
  have one : y 0=1 := by rw [show y 0=ψ (x 0) from rfl,s.one,map_one]
  have fixed : y 1=1 := by rw [show y 1=ψ (x 1) from rfl,s.fixed,map_one]
  apply impossible (v:=y) (m:=m) (r:=ψ ∘ r)
  refine ⟨one,fixed,s.vis,s.wide,h,?_,first,?_⟩
  · intro i hi hj
    have b : r i=0 := Subtype.ext (z.low i hi hj)
    change ψ (r i)=0
    rw [b,map_zero]
  intro _ ng
  have ne : ψ (r 2)≠0 := by
    have e : ψ (r 2)= -2*y 6/3 := (h 2).trans (read y one m 2)
    rw [e]
    exact div_ne_zero (mul_ne_zero (by norm_num) ng) (by norm_num)
  have unit : IsUnit (r 2) := (residue_ne_zero_iff_isUnit _).mp ne
  obtain ⟨b,hb⟩ : ∃ b : A, b*r 2=p := by
    obtain ⟨u,e⟩ := unit
    exact ⟨p*↑u⁻¹,by rw [←e,mul_assoc,Units.inv_mul,mul_one]⟩
  have nz : ι (r 2)≠0 := fun e => unit.ne_zero (Subtype.ext e)
  have b1 : ι b*t=1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul,high]
    have f : ι b*ι (r 2)=ι p := by rw [←map_mul,hb]
    rw [high] at f
    linear_combination t*f
  obtain ⟨q,j,k⟩ := s.family b
  let w := ψ ∘ replace x b
  have f : q 10=0 := Subtype.ext (k.last (by change ι b*t=1;exact b1))
  refine ⟨w,?_,?_,?_⟩
  · intro i hi
    change ψ (replace x b i)=ψ (x i)
    rw [replace,ite_eq_right hi]
  · change ψ (r 1)-ψ (x 7)/2=ψ b*ψ (r 2)
    rw [←down,←map_mul,hb]
  change value (residue A ∘ replace x b) (part m 10)=0
  rw [←j,f,map_zero]

#print axioms no_solution
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
