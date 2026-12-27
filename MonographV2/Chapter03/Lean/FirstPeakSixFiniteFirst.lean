import FirstPeakSixFiniteRows
import FirstPeakSixColumn
import FirstPeakSixWord
import FirstPeakSixFiniteBlock6
import FirstPeakScalar

/-! Lift the five odd and two even residue conditions into the exact integral elimination. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Integer SixFinite
namespace Regular
variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

theorem known (hx : x 0=0) (h : Rows x) : Known x pool0 := by
  obtain ⟨h11,h10,h9,h7,h6,h5,h3⟩ := h
  have e : x 0^(0+1)=0 := by rw [pow_one,hx]
  intro p hp
  refine ⟨List.all_eq_true.mp seeds p hp,?_⟩
  simp only [pool0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact integer_even x e 162 6 (p:=low6) (by decide +kernel) h6
  · exact integer_even x e 162 5 (p:=low6) (by decide +kernel) h6
  · exact integer_even x e 162 4 (p:=low6) (by decide +kernel) h6
  · exact integer_even x e 162 6 (p:=low10) (by decide +kernel) h10
  · exact integer_even x e 162 5 (p:=low10) (by decide +kernel) h10
  · exact integer_even x e 162 4 (p:=low10) (by decide +kernel) h10
  · exact integer_odd x 162 (p:=low3) (by decide +kernel) h3
  · exact integer_odd x 162 (p:=low5) (by decide +kernel) h5
  · exact integer_odd x 162 (p:=low7) (by decide +kernel) h7
  · exact integer_odd x 162 (p:=low9) (by decide +kernel) h9
  · exact integer_odd x 162 (p:=low11) (by decide +kernel) h11

#print axioms known
end Regular
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The nonzero finite direction is supported on the target and b with the exact ratio 2/5. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc SixFinite
namespace Regular
variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

theorem eliminate (hx : x 0=0) (hf : x 8≠0) (h : Rows x) :
    2*x 5-5*x 6=0 ∧ x 4*x 7=0 ∧ x 3*x 7=0 ∧ x 1*x 7=0 ∧
      x 4^3*x 6=0 ∧ x 3^3*x 6=0 ∧ x 1^2*x 6=0 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := conclude x hf (known x hx h)
  have q : x 0^(0+1)=0 := by rw [pow_one,hx]
  have u := extract x q p307 (num 2*letter 4-num 5*letter 5) (by decide +kernel) a
  have l := extract x q p308 (letter 3*letter 6) (by decide +kernel) b
  have m := extract x q p309 (letter 2*letter 6) (by decide +kernel) c
  have n := extract x q p310 (letter 0*letter 6) (by decide +kernel) d
  have t := extract x q p311 (letter 3*letter 3*letter 3*letter 5) (by decide +kernel) e
  have y := extract x q p312 (letter 2*letter 2*letter 2*letter 5) (by decide +kernel) f
  have z := extract x q p313 (letter 0*letter 0*letter 5) (by decide +kernel) g
  simp only [Expr.read_mul,Expr.read_sub,num_read,map_ofNat,letter_read x (by decide : 0<42),
    letter_read x (by decide : 2<42),letter_read x (by decide : 3<42),
    letter_read x (by decide : 4<42),letter_read x (by decide : 5<42),
    letter_read x (by decide : 6<42)] at u l m n t y z
  simp only [pow_succ,pow_zero,one_mul]
  exact ⟨u,l,m,n,t,y,z⟩

theorem classify {u a p : K} {w : RowInput K} (hl : limit false u w a p)
    (ha : w.a=0) (hf : w.f≠0)
    (h : u≠0 ∨ w.b≠0 ∨ w.g≠0 ∨ p≠0 ∨ w.r≠0) :
    u≠0 ∧ 5*w.b=2*u ∧ w.g=0 ∧ p=0 ∧ w.r=0 ∧ w.d=0 ∧ w.s=0 ∧ w.t=0 := by
  obtain ⟨hp,hg,hr⟩ := regular_word hl ha hf
  have v : 2*u-5*w.b=0 ∧ w.d*w.r=0 ∧ w.s*w.r=0 ∧ w.t*w.r=0 ∧
      w.d^3*w.b=0 ∧ w.s^3*w.b=0 ∧ w.t^2*w.b=0 := eliminate (word u w.b w) rfl hf hr
  obtain ⟨q,d,s,t,m,n,l⟩ := v
  have r : w.r=0 := by
    by_contra j
    exact j (no_linear (word u w.b w) rfl hf hr ((mul_eq_zero.mp d).resolve_right j)
      ((mul_eq_zero.mp s).resolve_right j) ((mul_eq_zero.mp t).resolve_right j))
  have b : w.b≠0 := by
    intro z
    have k : u=0 := by rw [z] at q;linear_combination q/2
    simp [k,z,hg,hp,r] at h
  have e : 5*w.b=2*u := (sub_eq_zero.mp q).symm
  have j : u≠0 := by
    intro z
    rw [z,mul_zero] at e
    exact mul_ne_zero (by norm_num) b e
  exact ⟨j,e,hg,hp,r,eq_zero_of_pow_eq_zero ((mul_eq_zero.mp m).resolve_right b),
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp n).resolve_right b),eq_zero_of_pow_eq_zero ((mul_eq_zero.mp l).resolve_right b)⟩

#print axioms eliminate
#print axioms classify
end Regular
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! With integral t,c and finite quotient the target Y₂₉ itself measures the odd order. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K}

def RegularData (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) :=
  let y := Y.coeff 29
  Scale A.valuation Y w y ∧ A.valuation w.d<1 ∧ A.valuation w.s<1 ∧
    A.valuation w.t<1 ∧ A.valuation w.g<A.valuation y ∧
    A.valuation (entry Y w)<A.valuation y ∧ A.valuation w.r<A.valuation y ∧
    A.valuation (w.b/y-2/5)<1

theorem regular_data {o : K} (h : Model A.valuation Y w) (m : Scale A.valuation Y w o)
    (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hf : A.valuation w.f=1)
    (ht : A.valuation w.t≤1) (hc0 : A.valuation w.c≤1)
    (hx : A.valuation w.x≤1) : RegularData A Y w := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have hs := (h.low_integral hc ht (.inr (.inl hf))).1
  have lim := lift_limit m h hc ha hf ht hs hc0 false w.x hx rfl
  have un : red A w.f≠0 := fun z => ((red_vanish h.f).mp z).ne hf
  obtain ⟨yn,b,g,p,r,d,s,t⟩ := Regular.classify lim rfl un (active m)
  obtain ⟨by29,bb,bg,bp,br⟩ := sizes m
  let y := Y.coeff 29
  have unit : A.valuation (y/o)=1 := unit_read (reads.of_le by29) yn
  have ov := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  have yu : A.valuation y=A.valuation o := by
    rw [map_div₀,div_eq_one_iff_eq ov.ne'] at unit
    exact unit
  have nz := A.valuation.ne_zero_iff.mp (yu.trans_ne ov.ne')
  have small (k : K) (q : A.valuation (k/o)≤1) (z : red A (k/o)=0) :
      A.valuation k<A.valuation y := by
    have u := (red_vanish q).mp z
    rw [map_div₀,div_lt_one₀ ov] at u
    exact u.trans_eq yu.symm
  refine ⟨⟨nz,yu.trans_lt m.small,yu.trans m.largest,
      fun j a e => (m.lower j a e).trans_eq yu.symm⟩,(red_vanish h.d).mp d,
    (red_vanish hs).mp s,(red_vanish ht).mp t,small _ bg g,small _ bp p,small _ br r,?_⟩
  have n : reads A (5:K) 5 := by
    have e := read_scalar (5:A)
    change reads A (A.subtype 5) (residue A 5) at e
    rw [map_ofNat,map_ofNat] at e
    exact e
  have z := (n.mul (reads.of_le bb)).sub (reads.of_le by29).twice
  change 5*red A (w.b/o)=2*red A (Y.coeff 29/o) at b
  rw [b,sub_self] at z
  have l := (red_vanish z.1).mp z.2
  have u : A.valuation (5:K)=1 := by simpa using hc.integer_unit 5 (by decide)
  change A.valuation (w.b/y-2/5)<1
  rw [show w.b/y-2/5=(5*(w.b/o)-2*(y/o))/(5*(y/o)) by
      rw [sub_div,mul_div_mul_left _ _ (by norm_num : (5:K)≠0),div_div_div_cancel_right₀ m.nz,
        mul_div_mul_right _ _ (div_ne_zero nz m.nz)],map_div₀,map_mul A.valuation 5 (y/o),u,unit,one_mul,div_one]
  exact l

#print axioms regular_data
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
