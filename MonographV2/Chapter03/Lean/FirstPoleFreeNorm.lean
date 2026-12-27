import FirstPoleWideMixedB
import FirstPoleWideThin
import FirstPoleWideRowThree

/-! The fifth-degree coefficient of the remainder is the odd scale. A combination of degrees nine and eleven exhibits an actual unit before any comparison of the two displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

def gain (q r ω : K) := 2*q*(r/ω)
def offset (T V W P O : K[X]) (z x y ω : K) :=
    V.coeff 6*(e11 V W P O z x/ω)-e9 T V W P O z x y/ω

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem gain_formula (g : L.coeff 5=ω) :
    let x := z*s
    let y := z*r
    gain (z^2*c) r ω=1+z*offset T V W P O z x y ω+W.coeff 1/ω*x^2 := by
  intro x y
  obtain ⟨a,_,b⟩ := h.top.normalized h.inv
  rw [g] at b
  unfold gain offset x y
  linear_combination V.coeff 6*a/ω-b/ω+div_self h.ne

theorem offset_bounded :
    A.valuation (offset T V W P O z (z*s) (z*r) ω)≤1 := by
  obtain ⟨a,_,b⟩ := h.good.upper_errors h.small.le h.tiny.le h.shift h.linear
  have up {x : K} (u : A.valuation x≤A.valuation ω) : A.valuation (x/ω)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr u
  exact A.valuation.map_sub_le (Six.times_bounded A.valuation (h.good.v0 6).1 (up a)) (up b)

theorem gain_unit (g : L.coeff 5=ω) (ex : red A (z*s)=0) :
    reads A (gain (z^2*c) r ω) 1 := by
  have n : reads A (1:K) 1 := ⟨(map_one _).le,red_one _⟩
  have p := reads.odd (i:=1) h.ne h.good.w (by decide)
  have a := reads.of_le h.shift
  have u := n.add ((reads.of_lt h.tiny).mul (reads.of_le (offset_bounded h)))
  have m := u.add (p.mul (a.mul a))
  rw [ex,zero_mul,zero_mul,mul_zero,add_zero,add_zero] at m
  rw [gain_formula h g,pow_two (z*s)]
  exact m

theorem nonzero (g : L.coeff 5=ω) (ex : red A (z*s)=0) :
    z^2*c≠0 ∧ z*r/ω≠0 ∧ gain (z^2*c) r ω≠0 := by
  have m := val_unit (gain_unit h g ex) one_ne_zero
  have q := A.valuation.ne_zero_iff.mp (m.trans_ne one_ne_zero)
  have zc : z^2*c≠0 := by intro u;rw [u,gain,mul_zero,zero_mul] at q;exact q rfl
  have rn : r≠0 := by intro u;rw [u,gain,zero_div,mul_zero] at q;exact q rfl
  exact ⟨zc,div_ne_zero (mul_ne_zero h.inv_ne rn) h.ne,q⟩

theorem shift_rate [CharZero K] (g : L.coeff 5=ω) (ex : red A (z*s)=0) :
    let d := z*r/ω
    let u := gain (z^2*c) r ω
    let e := 2/u
    z=e*(z^2*c)*d ∧ reads A e 2 := by
  intro d u e
  have n : u≠0 := (nonzero h g ex).2.2
  have val : A.valuation u=1 := val_unit (gain_unit h g ex) one_ne_zero
  have eb : A.valuation e≤1 := by unfold e;rw [map_div₀,val,h.two,div_one]
  have m : e*u=2 := div_mul_cancel₀ _ n
  have a := ((reads.of_le eb).mul (gain_unit h g ex)).2
  change red A (e*u)=red A e*1 at a
  have v2 : reads A (2:K) 2 := natural 2
  rw [m,mul_one,v2.2] at a
  refine ⟨?_,eb,a.symm⟩
  unfold u gain at m
  unfold d
  linear_combination -z*m/2

#print axioms gain_formula
#print axioms gain_unit
#print axioms nonzero
#print axioms shift_rate
end


section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem tenth_scaled :
    let d := z*r/ω
    let x := z*s
    let E := e10 T V W P O z x (z*r)
    gain (z^2*c) r ω*x=d*(L.coeff 6-ω^2*d^2-z*E+W.coeff 2*x^2) := by
  intro d x E
  have eq := (h.top.normalized h.inv).2.1
  change 0=z*E-L.coeff 6+2*(z^2*c)*s+(z*r)^2-W.coeff 2*x^2 at eq
  have vd : ω^2*d^2=(z*r)^2 := by unfold d;rw [←mul_pow,mul_div_cancel₀ _ h.ne]
  rw [vd]
  unfold gain x d
  unfold x at eq
  linear_combination -(z*r/ω)*eq

theorem eleventh_scaled :
    let d := z*r/ω
    let x := z*s
    let p := P.coeff 11/ω
    let n := adjustedN V P/ω
    z^2*c*p=z*(n+z*(O.coeff 11/ω)+x*p*W.coeff 2)+2*x*d := by
  intro d x p n
  have e := (h.top.normalized h.inv).1
  dsimp only [e11] at e
  unfold p n d x adjustedN
  linear_combination e/ω

theorem reduced_shift_value (g : L.coeff 5=ω) (ex : red A (z*s)=0) :
    let d := z*r/ω
    let x := z*s
    reads A (x/d) (view A ω L 6) := by
  intro d x
  have e0 := reads.of_lt h.tiny
  have a := reads.even (i:=6) h.good.l (by decide)
  have u := gain_unit h g ex
  have up := (h.good.upper_errors h.small.le h.tiny.le h.shift h.linear).2.1
  have k := reads.even (i:=2) h.good.w (by decide)
  have y := reads.of_le h.shift
  rw [ex] at y
  have n := reads.of_lt (h.linear.trans_lt h.small)
  have q := ((a.sub (n.mul n)).sub (e0.mul (reads.of_le up))).add (k.mul (y.mul y))
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at q
  have dn : d≠0 := (nonzero h g ex).2.1
  have eq : gain (z^2*c) r ω*(x/d)=L.coeff 6-(z*r)*(z*r)-z*e10 T V W P O z x (z*r)+
      W.coeff 2*(x*x) := by
    rw [←mul_div_assoc]
    apply (div_eq_iff dn).mpr
    have v : ω^2*d^2=(z*r)^2 := by unfold d;rw [←mul_pow,mul_div_cancel₀ _ h.ne]
    have e := tenth_scaled h
    change gain (z^2*c) r ω*x=d*(L.coeff 6-ω^2*d^2-z*e10 T V W P O z x (z*r)+W.coeff 2*x^2) at e
    rw [v] at e
    linear_combination e
  have bound := q.1
  change A.valuation (L.coeff 6-(z*r)*(z*r)-z*e10 T V W P O z x (z*r)+
      W.coeff 2*(x*x))≤1 at bound
  rw [←eq,map_mul,val_unit u one_ne_zero,one_mul] at bound
  have rd := (u.mul (reads.of_le bound)).2
  rw [eq,one_mul] at rd
  exact ⟨bound,rd.symm.trans q.2⟩

#print axioms tenth_scaled
#print axioms eleventh_scaled
#print axioms reduced_shift_value
end


section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem displacement_identity (g : L.coeff 5=ω) (ex : red A (z*s)=0) :
    let d := z*r/ω
    let x := z*s
    let u := x/d
    let E := e10 T V W P O z x (z*r)
    let R := -(E+u*offset T V W P O z x (z*r) ω)
    let S := W.coeff 2-u*(W.coeff 1/ω)
    x=d*u ∧ u=L.coeff 6-ω^2*d^2+z*R+x^2*S ∧
      A.valuation R≤1 ∧ A.valuation S≤1 := by
  intro d x u E R S
  have dn : d≠0 := (nonzero h g ex).2.1
  have eq : x=d*u := (mul_div_cancel₀ _ dn).symm
  have z₀ : gain (z^2*c) r ω*u=L.coeff 6-ω^2*d^2-z*E+W.coeff 2*x^2 := by
    apply mul_left_cancel₀ dn
    rw [mul_left_comm,←eq]
    exact tenth_scaled h
  have ub : A.valuation u≤1 := (reduced_shift_value h g ex).1
  refine ⟨eq,?_,?_,?_⟩
  · have ge : gain (z^2*c) r ω=1+z*offset T V W P O z x (z*r) ω+W.coeff 1/ω*x^2 :=
      gain_formula h g
    unfold R S
    linear_combination z₀-u*ge
  · unfold R
    rw [A.valuation.map_neg]
    exact A.valuation.map_add_le
      (h.good.upper_errors h.small.le h.tiny.le h.shift h.linear).2.1
      (Six.times_bounded A.valuation ub (offset_bounded h))
  exact A.valuation.map_sub_le (h.good.w 2).1
    (Six.times_bounded A.valuation ub ((reads.odd (i:=1) h.ne h.good.w (by decide)).1))

#print axioms displacement_identity
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
