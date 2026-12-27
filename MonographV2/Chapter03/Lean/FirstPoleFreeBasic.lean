import FirstPoleFreeVal
import FirstPoleFreeDef

/-! Integral linear combinations of the small target terms. Both generators are retained independently so that a cancellation cannot be used as a bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4020000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

def Controlled (A : ValuationSubring K) (a b v : K) : Prop :=
  ∃ x y : K, A.valuation x≤1 ∧ A.valuation y≤1 ∧ v=a*x+b*y

namespace Controlled
variable {A : ValuationSubring K} {a b r s z : K}

theorem left (A : ValuationSubring K) (a b : K) : Controlled A a b a :=
  ⟨1,0,(map_one _).le,(map_zero _).le.trans zero_le,by ring⟩
theorem right (A : ValuationSubring K) (a b : K) : Controlled A a b b :=
  ⟨0,1,(map_zero _).le.trans zero_le,(map_one _).le,by ring⟩

theorem mul (p : Controlled A a b r) (u : A.valuation z≤1) :
    Controlled A a b (r*z) := by
  obtain ⟨x,y,h,k,e⟩ := p
  exact ⟨x*z,y*z,Six.times_bounded A.valuation h u,Six.times_bounded A.valuation k u,by rw [e];ring⟩

theorem times (u : A.valuation z≤1) (p : Controlled A a b r) :
    Controlled A a b (z*r) := by rw [mul_comm];exact p.mul u

theorem add (p : Controlled A a b r) (q : Controlled A a b s) :
    Controlled A a b (r+s) := by
  obtain ⟨x,y,h,k,e⟩ := p
  obtain ⟨u,v,h₁,k₁,f⟩ := q
  exact ⟨x+u,y+v,A.valuation.map_add_le h h₁,A.valuation.map_add_le k k₁,by rw [e,f];ring⟩

theorem sub (p : Controlled A a b r) (q : Controlled A a b s) :
    Controlled A a b (r-s) := by
  obtain ⟨x,y,h,k,e⟩ := p
  obtain ⟨u,v,h₁,k₁,f⟩ := q
  exact ⟨x-u,y-v,A.valuation.map_sub_le h h₁,A.valuation.map_sub_le k k₁,by rw [e,f];ring⟩

theorem nat_mul (p : Controlled A a b r) (m : ℕ) : Controlled A a b (m*r) :=
  p.times (natural (A:=A) m).1

theorem div_nat [CharZero (ResidueField A)] (p : Controlled A a b r) (m : ℕ) (u : m≠0) :
    Controlled A a b (r/m) := by
  have h := val_unit (natural (A:=A) m) (Nat.cast_ne_zero.mpr u)
  rw [div_eq_mul_inv]
  exact p.mul (by rw [map_inv₀,h,inv_one])

theorem vanish (p : Controlled A a b r) (v : reads A (a/z) 0) (w : reads A (b/z) 0) :
    reads A (r/z) 0 := by
  obtain ⟨x,y,h,k,e⟩ := p
  have h₀ := (v.mul (reads.of_le h)).add (w.mul (reads.of_le k))
  rw [e]
  convert h₀ using 1 <;> ring

theorem bounded (p : Controlled A a b r) (v : A.valuation (a/z)≤1)
    (w : A.valuation (b/z)≤1) : A.valuation (r/z)≤1 := by
  obtain ⟨x,y,h,k,e⟩ := p
  have h₀ := ((reads.of_le v).mul (reads.of_le h)).add
    ((reads.of_le w).mul (reads.of_le k))
  rw [e]
  convert h₀.1 using 2
  ring

#print axioms vanish
#print axioms bounded
end Controlled

section
variable {A : ValuationSubring K} {ω k h b l y : K}
theorem odd_split [CharZero K] [CharZero (ResidueField A)] (u : A.valuation k≤1)
    (eq : y=3*b+2*l) (e : Controlled A h (k*((b-2*l)/ω)) (y/ω)) :
    let q := k*((b-2*l)/ω)
    Controlled A h q (k*(b/ω)) ∧ Controlled A h q (k*(l/ω)) := by
  intro q
  have r := Controlled.right A h q
  have f := e.times u
  constructor
  · have d : k*(b/ω)=(k*(y/ω)+q)/4 := by unfold q;rw [eq];ring
    rw [d]
    exact (f.add r).div_nat 4 (by decide)
  have d : k*(l/ω)=(k*(y/ω)-3*q)/8 := by unfold q;rw [eq];ring
  rw [d]
  exact (f.sub (r.nat_mul 3)).div_nat 8 (by decide)

#print axioms odd_split
end


section
open Linear
variable {A : ValuationSubring K} {ω τ R r h b : K}
theorem target_control (nt : τ≠0) (s : A.valuation (R/τ)=1)
    (e : R/ω=24*h-15*b) (q : A.valuation (r/τ)≤1) :
    Controlled A h b (r/ω) := by
  have d := A.valuation.ne_zero_iff.mp (s.trans_ne one_ne_zero)
  have u : A.valuation ((r/τ)/(R/τ))≤1 := by rw [map_div₀,s,div_one];exact q
  have ep : r/ω=(24*h-15*b)*((r/τ)/(R/τ)) := by
    rw [←e]
    have nr : R≠0 := by intro v;rw [v,zero_div] at d;exact d rfl
    by_cases n : ω=0
    · rw [n,div_zero,div_zero,zero_mul]
    field_simp [nt,nr,n]
  rw [ep]
  have a : Controlled A h b (24*h) := (Controlled.left A h b).nat_mul 24
  have f : Controlled A h b (15*b) := (Controlled.right A h b).nat_mul 15
  exact (a.sub f).mul u

def UpperError (A : ValuationSubring K) (ω : K) (V W : K[X]) (t : K) : Prop :=
  Controlled A (adjustedH V W/ω) (kCol V W*(lambdaCol V W/ω)) t

variable {Y V W : K[X]}
theorem target_controlled (nt : τ≠0)
    (unit : A.valuation ((8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)/τ)=1)
    (yc : (parityGrade A.valuation (A.valuation τ)).Good Y)
    (eq : 24*adjustedH V W-15*kCol V W*lambdaCol V W=
        8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)
    (ω : K) (i : ℕ) (hi : i%2=1) : UpperError A ω V W (Y.coeff i/ω) := by
  have e := reads.odd (i:=i) nt yc hi
  unfold UpperError
  refine target_control nt unit ?_ e.1
  rw [←eq]
  ring

#print axioms target_control
#print axioms target_controlled
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
